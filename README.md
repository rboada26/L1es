# L1ES - Cache Simulator and Side-Channel Attack Demonstration

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)
[![Rust](https://img.shields.io/badge/rust-%23000000.svg?style=flat&logo=rust&logoColor=white)](https://www.rust-lang.org/)

## ✅ Reproducing the verification results

This project checks the simulator with three tools: Verus (proofs), Kani (bounded model
checking) and AFL++ (fuzzing). The crate lives in the `L1es/` subdirectory, so every
command below starts from there:

```bash
git clone https://github.com/rboada26/L1es
cd L1es/L1es
cargo test              # sanity check: expect "31 passed" (the later, empty test runs show 0)
```

### 1. Verus (theorem proving), about 1 minute

**Install:**
1. Download the Verus release `0.2026.11.22.1ce6a59` for your platform from
   <https://github.com/verus-lang/verus/releases> and put its folder on your `PATH`.
2. Install the Rust toolchain it needs: `rustup install 1.100.0`.
3. On macOS, run the release's `macos_allow_gatekeeper.sh` once, so Gatekeeper lets the
   binaries run.

`Cargo.toml` already pins the matching `vstd`.

**Run:**

```bash
cargo verus verify
```

**Expected:** two result lines, in about 40 s:

```
verification results:: 173 verified, 0 errors   # the library (src/lib.rs), where the proofs are
verification results:: 0 verified, 0 errors     # the command-line binary, which has no proofs of its own
```

- If it finishes immediately without printing those lines, Cargo reused a cached result. Run
  `touch src/lib.rs` and try again.
- `grep -n "admit()" src/*.rs` prints nothing, so no lemma is assumed.
  `grep -n "pub assume_specification" src/*.rs` lists the two trusted standard-library specs.

**Where the theorems are:**
- [`src/paging.rs`](L1es/src/paging.rs): the paging model, with LRU 2-competitiveness,
  FIFO = LRU in the worst case, and MRU optimal on looping scans.
- [`src/cache.rs`](L1es/src/cache.rs): transparency and timing, plus the theorems that
  connect the simulator to the paging model.
- [`src/set.rs`](L1es/src/set.rs): LRU, FIFO and MRU victim selection.

The main theorems, by name:

| Property | Theorem |
|---|---|
| Transparency | `Cache::read`'s contract, in `src/cache.rs` |
| LRU is 2-competitive with twice the cache | `lru_2_competitive` (paging model); `Cache::lemma_set_misses_2_competitive` (simulator) |
| FIFO's worst case equals LRU's | `fifo_2_competitive`, `fifo_lru_same_bound`, `lru_fifo_ratio_tight` |
| MRU is optimal on looping file reads | `mru_is_opt_on_file_scan` (paging model); `Cache::lemma_set_mru_is_opt_on_loop` (simulator) |

### 2. Kani (bounded model checking), hours per harness

**Install:** Kani 0.68.0, Bitwuzla, and a one-file patch to the CBMC that Kani bundles. The
patch is required: the unpatched CBMC is unsound with Bitwuzla (CBMC issue #9215). Step-by-step
instructions are in [`kani/README.md`](L1es/kani/README.md#setup).

```bash
cargo install --locked kani-verifier --version 0.68.0
cargo kani setup
# then install Bitwuzla and the patched CBMC, as described in kani/README.md
```

**Run one harness at a time** with the script, which sets the loop bounds, the checks and the
solver that were used for the results:

```bash
kani/run_harness.sh transparency_direct_mapped   # reads return the written values
```

**Expected:** after about 2.5 hours (on average) on an M2 laptop, the output includes
`** 0 of 74 failed`, `** 1 of 1 cover properties satisfied` and `VERIFICATION:- SUCCESSFUL`.

- The harnesses are in `mod kani_checks` at the end of [`src/cache.rs`](L1es/src/cache.rs):
  `transparency_{direct_mapped,2way_lru,2way_fifo,2way_random,fully_associative}`,
  `preload_{direct_mapped,2way_lru,2way_fifo,2way_random,fully_associative}`, and
  `lru_competitive_{h1,h2}`.
- All five transparency harnesses pass at 4 operations, taking from 36 minutes to 7 hours each.
  `preload_direct_mapped` and `preload_2way_lru` pass as well. The other three preload harnesses
  and the paging harnesses have no result yet. [`kani/README.md`](L1es/kani/README.md#results)
  has the full table.

### 3. AFL++ (fuzzing)

The harnesses are in `L1es/fuzz/`, on `main` (the `fuzzing` branch has been merged). From
`L1es/L1es`:

```bash
cd fuzz
```

Full instructions are in [`fuzz/README.md`](L1es/fuzz/README.md). AFL++ was run on Linux (Ubuntu).

**Setup:**

```bash
cargo install cargo-afl --version 0.15.20 --locked   # must match the afl version in fuzz/Cargo.toml
cargo afl config --build                             # builds AFL++
echo core | sudo tee /proc/sys/kernel/core_pattern   # Linux: otherwise crashes show up as timeouts (resets on reboot)
cargo afl build
```

**Quick check: replay the two bugs the fuzzer found.** Each command should panic:

```bash
AFL_FUZZER_LOOPCOUNT=1 target/debug/transparency < findings/F1-preload-overflow.bin   # F1: preload address overflow
AFL_FUZZER_LOOPCOUNT=1 target/debug/fifo         < findings/F2-fifo-after-flush.bin   # F2: FIFO evicts the wrong line after a flush
```

**Fuzz a harness for 5 minutes.** The harnesses are `transparency`, `lru`, `fifo`, `mru`,
`competitive`, `mru_scan` and `smoke`:

```bash
mkdir -p out
AFL_SKIP_CPUFREQ=1 cargo afl fuzz -V 300 -i seeds/lru -o out/lru target/debug/lru
```

**Expected:**
- `lru`, `mru`, `competitive`, `mru_scan` and `smoke` report no crashes.
- `fifo` finds F2 within seconds.
- `transparency` finds only F1.

Campaign results are in [`fuzz/REPORT.md`](L1es/fuzz/REPORT.md).

---

A comprehensive cache simulator and timing-based side-channel attack demonstration tool designed for security research, education, and microarchitectural analysis.

## 🌟 Features

### Cache Simulation
- 🔧 **Multiple Cache Architectures**: Direct-mapped, set-associative, fully associative
- ⚙️ **Configurable Parameters**: Cache size, line size, associativity, replacement policies
- 📈 **Replacement Policies**: LRU, FIFO, MRU, Random
- 📊 **Real-time Statistics**: Hit rates, access times, cache pressure analysis

### Side-Channel Attack Simulations
- 🎯 **Prime+Probe**: Cache set monitoring and eviction-based attacks
- 🔄 **Flush+Reload**: Shared memory timing attacks
- 🧠 **Spectre**: Speculative execution vulnerability simulation with branch prediction
- 💥 **Meltdown**: Out-of-order execution privilege bypass demonstration

### Data Analysis & Export
- 📊 **CSV Export**: Detailed numerical data for statistical analysis
- 📋 **JSON Export**: Structured data with comprehensive metadata
- 📈 **Timing Analysis**: Per-access timing data for research
- 📝 **Comprehensive Reports**: Attack effectiveness and configuration comparisons

## 🚀 Installation

### Prerequisites
- [Rust](https://rustup.rs/) (1.70.0 or later)

### From Source
```bash
# Clone the repository
git clone https://github.com/rboada26/L1es
cd L1es/L1es

# Build and install
cargo build --release
cargo install --path .

# Verify installation
l1es --version
```

## 📖 Usage

### Basic Commands

#### Cache Configuration Testing
```bash
# Test a 32KB, 4-way cache
l1es basic --size 32 --ways 4

# Export detailed timing data
l1es --csv --json basic --size 16 --ways 2

# Verbose output with statistics
l1es --verbose basic --size 64 --ways 8 --line-size 128
```

#### Cache Architecture Comparison
```bash
# Compare different cache configurations
l1es compare --all-policies

# Detailed comparison with data export
l1es --csv --verbose compare --all-ways

# Custom output directory
l1es --output research_data compare --all-policies
```

### Attack Simulations

#### Individual Attacks
```bash
# Prime+Probe attack on cache set 5
l1es attack prime-probe --target-set 5

# Flush+Reload monitoring 10 addresses
l1es attack flush-reload --addresses 10

# Spectre attack with custom secret
l1es attack spectre --secret "CONFIDENTIAL_DATA"

# Meltdown simulation
l1es attack meltdown --kernel-data "KERNEL_SECRET"
```

#### Comprehensive Attack Analysis
```bash
# Run all attacks with full data export
l1es --csv --json --verbose attack all

# Attack analysis with custom output
l1es --csv --output attack_analysis attack all
```

### Advanced Usage

#### Benchmarking
```bash
# Performance benchmark suite
l1es benchmark --iterations 5000 --detailed

# Custom benchmark with timing analysis
l1es --csv benchmark --iterations 1000 --detailed
```

#### Research Reports
```bash
# Generate attack effectiveness report
l1es report --configs "direct,2way,4way" --scenarios "aes,rsa"

# Comprehensive vulnerability analysis
l1es --json --verbose report --configs "all" --scenarios "crypto"
```

## 📊 Output Formats

### CSV Output
Detailed numerical data suitable for statistical analysis:
```csv
timestamp,config_name,test_name,hit_rate,miss_rate,avg_access_time,cache_size_kb,associativity,attack_success,leaked_bytes,total_accesses
2024-01-01T12:00:00Z,"4-way 32KB LRU",basic_test,0.75,0.25,25.5,32,4,N/A,0,1000
```

### JSON Output
Structured data with comprehensive metadata:
```json
{
  "timestamp": "2024-01-01T12:00:00Z",
  "config_name": "4-way 32KB LRU",
  "cache_stats": {
    "hit_rate": 0.75,
    "total_accesses": 1000,
    "average_access_time": 25.5
  },
  "attack_results": {
    "attack_type": "prime_probe",
    "success_rate": 0.85,
    "leaked_bytes": 12
  }
}
```

### Timing Data
Per-access timing information:
```csv
simulation_id,address,access_time,cache_hit,timestamp
0,0x1000,100,false,1
0,0x1000,1,true,2
```

## 🎓 Research Applications

### Security Research
- **Vulnerability Assessment**: Analyze cache-based side-channel susceptibility
- **Attack Development**: Test and refine timing-based attack techniques
- **Defense Evaluation**: Assess mitigation strategy effectiveness

### Education
- **Computer Architecture**: Demonstrate cache behavior and design trade-offs
- **Security Education**: Interactive side-channel attack learning
- **Performance Analysis**: Cache optimization and tuning

### Industry Applications
- **Processor Design**: Cache architecture security analysis
- **Software Security**: Application vulnerability assessment
- **Performance Engineering**: Cache-aware optimization

## 🔬 Technical Details

### Supported Cache Configurations
- **Direct-Mapped**: 1-way associative, simple and fast
- **Set-Associative**: 2-way, 4-way, 8-way, 16-way configurations
- **Fully Associative**: Maximum flexibility, complex replacement

### Attack Implementations
- **Prime+Probe**: Eviction set generation, cache set monitoring
- **Flush+Reload**: Shared memory exploitation, precise timing
- **Spectre**: Branch prediction training, speculative execution
- **Meltdown**: Privilege bypass simulation, out-of-order effects

### Timing Model
- **Cache Hit**: 1-3 cycles (configurable)
- **Cache Miss**: 100-300 cycles (configurable)
- **Memory Hierarchy**: L1, L2, L3 simulation support

## 🛠️ Development

### Building from Source
```bash
# Clone and build
git clone https://github.com/rboada26/L1es
cd L1es/L1es
cargo build --release

# Run tests
cargo test

# Generate documentation
cargo doc --open
```


### Related Tools
- [Mastik](https://cs.adelaide.edu.au/~yval/Mastik/) - Micro-architectural attack toolkit
- [Intel Pin](https://software.intel.com/content/www/us/en/develop/articles/pin-a-dynamic-binary-instrumentation-tool.html) - Dynamic instrumentation
- [Cachegrind](https://valgrind.org/docs/manual/cg-manual.html) - Cache profiling

## 📄 License

This project is licensed under the MIT License - see the [LICENSE](LICENSE) file for details.

## ⚠️ Disclaimer

This tool is designed for educational and research purposes only. Users are responsible for ensuring ethical and legal use of this software. The authors are not responsible for any misuse or damage caused by this tool.


## 🎯 Roadmap

- [ ] GPU cache simulation
- [ ] Network-based attacks
- [ ] Real hardware integration
- [ ] Web-based visualization
- [ ] ARM architecture support
- [ ] Cross-core attack simulation

