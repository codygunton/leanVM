module

public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The loaded image of the witness host, for the setups' preconditions

`imgMap`: the constants, tables, functions and jump targets that `TOPOLOGY`'s and the pool's setups name
(`Statement/Runtime/Setup.lean`), each at an address of its own from `0x20000`. `slotMap`: the GOT slots of the C
library's functions that they call, besides those of `runtimeSyms` and `threadSyms`. `imgSegs`: the bytes there that are
not `0`: the strings, the vectors, the tables, and the words that hold a function's address. The functions have no code:
no contract here runs them.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime

def imgMap : List (Label × Nat) := [
  (".LCPI584_0", 0x20000), (".LCPI584_1", 0x20010), (".LCPI584_2", 0x20020), (".LCPI584_3", 0x20030),
  (".LCPI584_4", 0x20040), (".LCPI584_5", 0x20050), (".LCPI584_6", 0x20060), (".LCPI584_7", 0x20070),
  (".LCPI584_9", 0x20080), (".LCPI584_10", 0x200a0), (".LCPI584_11", 0x200b0), (".LCPI584_12", 0x200c0),
  (".LCPI584_13", 0x200e0), (".LCPI584_14", 0x200f0), (".LCPI584_15", 0x20100), (".LCPI584_16", 0x20110),
  (".LCPI584_17", 0x20120), (".LCPI584_18", 0x20130), (".Lanon.d74135bdccc798679365a46b1d65ca28.478", 0x20140),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.90", 0x20160), (".Lanon.d74135bdccc798679365a46b1d65ca28.480", 0x20170),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.481", 0x20180),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.482", 0x201a0),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.483", 0x201b0), (".Lanon.607ba1a7bd7acfc380732952602b524f.45", 0x201d0),
  (".Lanon.607ba1a7bd7acfc380732952602b524f.30", 0x201f0), (".Lanon.607ba1a7bd7acfc380732952602b524f.31", 0x20210),
  (".Lanon.607ba1a7bd7acfc380732952602b524f.15", 0x20230), (".Lanon.607ba1a7bd7acfc380732952602b524f.46", 0x20250),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.479", 0x20290),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.131", 0x202b0),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.132", 0x202d0),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.476", 0x202f0),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.477", 0x20310),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.215", 0x20320),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.126", 0x20330), (".LCPI1115_0", 0x20340), (".LCPI1115_1", 0x20350),
  (".LCPI1115_2", 0x20360), (".LCPI1115_3", 0x20370), (".LCPI1115_4", 0x20380), (".LCPI1125_0", 0x20390),
  (".LCPI1110_0", 0x203a0), (".LCPI1117_0", 0x203b0), (".LCPI114_0", 0x203c0), (".LCPI859_0", 0x203d0),
  (".LCPI55_0", 0x203e0), (".LCPI572_0", 0x203f0), (".LCPI573_0", 0x20400),
  (".Lswitch.table._RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind", 0x20420),
  (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 0x204a0),
  (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 0x20570), (".Lanon.5b0891c04f682e9f79adc2d5f0bf2573.38", 0x20670),
  ("_RNvNtNtNtCskADBYZwJmSU_4core7unicode12unicode_data11white_space14WHITESPACE_MAP", 0x206a0),
  (".LJTI1108_0", 0x207a0), (".LJTI977_0", 0x207b0), (".Lanon.d74135bdccc798679365a46b1d65ca28.74", 0x207d0),
  (".LCPI593_0", 0x207f0), (".LCPI1071_0", 0x20800), (".Lanon.607ba1a7bd7acfc380732952602b524f.26", 0x20810),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.539", 0x20820), (".LJTI1119_0", 0x20840), (".LJTI1119_1", 0x208e0),
  (".LCPI1124_0", 0x20980), (".Lanon.d74135bdccc798679365a46b1d65ca28.10", 0x20990),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.71", 0x209c0), (".Lanon.607ba1a7bd7acfc380732952602b524f.10", 0x209e0),
  (".Lanon.607ba1a7bd7acfc380732952602b524f.12", 0x20a10), (".Lanon.607ba1a7bd7acfc380732952602b524f.11", 0x20a40),
  (".Lanon.607ba1a7bd7acfc380732952602b524f.19", 0x20a70),
  ("_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@TLSLD", 0x20a90),
  ("_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD", 0x20aa0),
  ("_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT@TLSLD", 0x20ab0),
  ("_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD", 0x20ac0),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.54", 0x20ad0), (".Lanon.d74135bdccc798679365a46b1d65ca28.446", 0x20ae0),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.4", 0x20af0), (".LLinuxHashmapRandomKeys_26", 0x20b00),
  (".LLinuxHashmapRandomKeys_10", 0x20b10), (".LLinuxHashmapRandomKeys_12", 0x20b20),
  (".LLinuxHashmapRandomKeys_24", 0x20b30), (".LLinuxHashmapRandomKeys_8", 0x20b40),
  (".LLinuxHashmapRandomKeys_16", 0x20b50), (".LLinuxHashmapRandomKeys_19", 0x20b60), (".LFsExists_3", 0x20b70),
  (".LFsExists_4", 0x20b80), (".LFsExists_2", 0x20b90), (".LFsExists_5", 0x20ba0), (".LPathComponentEq_3", 0x20bb0),
  (".LPathComponentEq_12", 0x20bc0), (".LPathComponentEq_11", 0x20bd0),
  ("_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtBc_2fs4FileE10initializeNCNvNtNtNtBc_3sys6random5linux9getrandom0NtNtNtCskADBYZwJmSU_4core2io5error5ErrorE0E0Bc_", 0x20be0),
  ("_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix14is_interrupted", 0x20bf0),
  ("_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind", 0x20c00),
  ("_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtCsbEINLP2WzYj_8parallel8topology8TopologyE10initializeNCINvB1a_11get_or_initNvB1I_16default_topologyE0zE0E0B1K_", 0x20c10),
  ("_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockRNtCsbEINLP2WzYj_8parallel4PoolE10initializeNCINvB1a_11get_or_initNCNvB1J_4pool0E0zE0E0B1J_", 0x20c20),
  ("_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtNtBc_6thread6thread6ThreadE10initializeNCINvB1a_11get_or_initNCNvB1a_10try_insert0E0zE0E0CsbEINLP2WzYj_8parallel", 0x20c30),
  ("_RNSNvYNCINvNtNtCs8ZKwes1zzDd_3std6thread9lifecycle15spawn_uncheckedNCNCNvCsbEINLP2WzYj_8parallel4pool0s_0uEs_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceuE9call_once6vtableB19_", 0x20c40),
  ("_RNvYNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups8quota_v10INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtNtBe_4path4PathEE9call_onceBe_", 0x20c50),
  ("_RNvYNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups8quota_v1s_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtNtBe_4path4PathEE9call_onceBe_", 0x20c60),
  ("_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups15find_mountpoint", 0x20c70),
  ("_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_str", 0x20c80),
  ("read", 0x20c90), ("getrandom", 0x20ca0), ("open64", 0x20cb0), ("sched_getaffinity", 0x20cc0),
  ("sysconf", 0x20cd0), ("close", 0x20ce0), ("lseek64", 0x20cf0), ("fstat64", 0x20d00), ("stat64", 0x20d10),
  ("statx", 0x20d20), ("getenv", 0x20d30), ("strlen", 0x20d40), ("dlsym", 0x20d50), ("pthread_attr_init", 0x20d60),
  ("pthread_attr_setstacksize", 0x20d70), ("pthread_attr_destroy", 0x20d80), ("pthread_create", 0x20d90),
  ("pthread_detach", 0x20da0), ("__errno_location", 0x20db0), ("pthread_setspecific", 0x20dc0),
  ("pthread_self", 0x20dd0), ("pthread_setname_np", 0x20de0), ("pthread_key_create", 0x20df0),
  ("pthread_key_delete", 0x20e00),
  ("_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL@DTPOFF", 0x0)]

def slotMap : List (Label × Nat) := [
  ("read", 0x20e40), ("getrandom", 0x20e48), ("open64", 0x20e50), ("sched_getaffinity", 0x20e58),
  ("sysconf", 0x20e60), ("close", 0x20e68), ("lseek64", 0x20e70), ("fstat64", 0x20e78), ("stat64", 0x20e80),
  ("statx", 0x20e88), ("getenv", 0x20e90), ("strlen", 0x20e98), ("dlsym", 0x20ea0), ("pthread_attr_init", 0x20ea8),
  ("pthread_attr_setstacksize", 0x20eb0), ("pthread_attr_destroy", 0x20eb8), ("pthread_create", 0x20ec0),
  ("pthread_detach", 0x20ec8)]

/-- The runs of bytes that are not all `0`. -/
def imgSegs : List (Nat × List UInt8) := [
  (0x20120, [
    0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (0x20160, [
    99, 112, 117]),
  (0x20170, [
    99, 112, 117, 46, 99, 102, 115, 95, 113, 117, 111, 116, 97, 95, 117, 115, 99, 112, 117, 46, 99, 102, 115, 95,
    112, 101, 114, 105, 111, 100, 95, 117, 115]),
  (0x201a1, [
    115]),
  (0x20210, [
    67, 112, 117, 115, 95, 97, 108, 108, 111, 119, 101, 100, 95, 108, 105, 115, 116, 58]),
  (0x20250, [
    27, 47, 115, 121, 115, 47, 100, 101, 118, 105, 99, 101, 115, 47, 115, 121, 115, 116, 101, 109, 47, 99, 112, 117,
    47, 99, 112, 117, 192, 30, 47, 116, 111, 112, 111, 108, 111, 103, 121, 47, 116, 104, 114, 101, 97, 100, 95, 115,
    105, 98, 108, 105, 110, 103, 115, 95, 108, 105, 115, 116, 0, 0, 0, 0, 80, 12, 2, 0, 0, 0, 0, 0, 96, 12, 2, 0, 0,
    0, 0, 0, 112, 12, 2, 0, 0, 0, 0, 0]),
  (0x202b1, [
    115]),
  (0x202d1, [
    115]),
  (0x202f0, [
    47, 112, 114, 111, 99, 47, 115, 101, 108, 102, 47, 109, 111, 117, 110, 116, 105, 110, 102, 111]),
  (0x20310, [
    99, 103, 114, 111, 117, 112]),
  (0x20330, [
    0]),
  (0x20340, [
    245, 245, 245, 245, 245, 245, 245, 245, 245, 245, 245, 245, 245, 245, 245, 245, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10,
    10, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 223, 223, 223, 223, 223, 223, 223, 223,
    223, 223, 223, 223, 223, 223, 223, 223, 0, 0, 0, 0, 0, 0, 0, 0, 32, 32, 32, 32, 32, 32, 32, 32, 0, 1, 1, 1, 1,
    1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1,
    1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1,
    1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]),
  (0x204a0, [
    48, 48, 48, 49, 48, 50, 48, 51, 48, 52, 48, 53, 48, 54, 48, 55, 48, 56, 48, 57, 49, 48, 49, 49, 49, 50, 49, 51,
    49, 52, 49, 53, 49, 54, 49, 55, 49, 56, 49, 57, 50, 48, 50, 49, 50, 50, 50, 51, 50, 52, 50, 53, 50, 54, 50, 55,
    50, 56, 50, 57, 51, 48, 51, 49, 51, 50, 51, 51, 51, 52, 51, 53, 51, 54, 51, 55, 51, 56, 51, 57, 52, 48, 52, 49,
    52, 50, 52, 51, 52, 52, 52, 53, 52, 54, 52, 55, 52, 56, 52, 57, 53, 48, 53, 49, 53, 50, 53, 51, 53, 52, 53, 53,
    53, 54, 53, 55, 53, 56, 53, 57, 54, 48, 54, 49, 54, 50, 54, 51, 54, 52, 54, 53, 54, 54, 54, 55, 54, 56, 54, 57,
    55, 48, 55, 49, 55, 50, 55, 51, 55, 52, 55, 53, 55, 54, 55, 55, 55, 56, 55, 57, 56, 48, 56, 49, 56, 50, 56, 51,
    56, 52, 56, 53, 56, 54, 56, 55, 56, 56, 56, 57, 57, 48, 57, 49, 57, 50, 57, 51, 57, 52, 57, 53, 57, 54, 57, 55,
    57, 56, 57, 57]),
  (0x20570, [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (0x20688, [
    128, 12, 2, 0, 0, 0, 0, 0]),
  (0x207a0, [
    208, 3, 0, 0, 224, 3, 0, 0, 240, 3, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 16, 4, 0, 0, 32, 4, 0, 0, 0, 4, 0, 0, 16, 4,
    0, 0, 32, 4, 0, 0]),
  (0x20810, [
    9, 112, 97, 114, 97, 108, 108, 101, 108, 45, 192, 0, 0, 0, 0, 0, 95, 95, 112, 116, 104, 114, 101, 97, 100, 95,
    103, 101, 116, 95, 109, 105, 110, 115, 116, 97, 99, 107, 0]),
  (0x20840, [
    192, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 224, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0,
    208, 2, 0, 0, 208, 2, 0, 0, 240, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0,
    208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 0, 3, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0,
    208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0,
    208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 208, 2, 0, 0, 192, 2, 0, 0]),
  (0x208e0, [
    32, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 112, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2,
    0, 0, 48, 2, 0, 0, 80, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0,
    48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 128, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2,
    0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0,
    48, 2, 0, 0, 48, 2, 0, 0, 48, 2, 0, 0, 32, 2, 0, 0]),
  (0x209b0, [
    224, 11, 2, 0, 0, 0, 0, 0]),
  (0x209c8, [
    0, 12, 2, 0, 0, 0, 0, 0, 240, 11, 2, 0, 0, 0, 0, 0]),
  (0x20a00, [
    16, 12, 2, 0, 0, 0, 0, 0]),
  (0x20a30, [
    32, 12, 2, 0, 0, 0, 0, 0]),
  (0x20a60, [
    48, 12, 2, 0, 0, 0, 0, 0]),
  (0x20a88, [
    64, 12, 2, 0, 0, 0, 0, 0]),
  (0x20e40, [
    144, 12, 2, 0, 0, 0, 0, 0, 160, 12, 2, 0, 0, 0, 0, 0, 176, 12, 2, 0, 0, 0, 0, 0, 192, 12, 2, 0, 0, 0, 0, 0, 208,
    12, 2, 0, 0, 0, 0, 0, 224, 12, 2, 0, 0, 0, 0, 0, 240, 12, 2, 0, 0, 0, 0, 0, 0, 13, 2, 0, 0, 0, 0, 0, 16, 13, 2,
    0, 0, 0, 0, 0, 32, 13, 2, 0, 0, 0, 0, 0, 48, 13, 2, 0, 0, 0, 0, 0, 64, 13, 2, 0, 0, 0, 0, 0, 80, 13, 2, 0, 0, 0,
    0, 0, 96, 13, 2, 0, 0, 0, 0, 0, 112, 13, 2, 0, 0, 0, 0, 0, 128, 13, 2, 0, 0, 0, 0, 0, 144, 13, 2, 0, 0, 0, 0, 0,
    160, 13, 2, 0, 0, 0, 0, 0])]

/-- The image's byte at the address `i`. -/
def imgByte (i : Nat) : UInt8 :=
  match imgSegs.find? fun s ↦ s.1 ≤ i && i < s.1 + s.2.length with
  | some s => s.2.getD (i - s.1) 0
  | none => 0

/-- A label's address in the image. -/
def imgAt (l : Label) : Nat := (imgMap.lookup l).getD 0

end ProverAsm.Runtime.LibcWitness

end
