module

public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Spec.Verifier.Keccak

/-!
# `prove_layer`'s read-only data

`keccak_gkr::prover::prove_layer` (`crates/prover/keccak_gkr/src/prover.rs`) on the pinned
`x86v3clmul` tier reads these constants on its paths that return: its `.LCPI228_*` constants, the
point tables `kernels::HIGH` and `kernels::LOW_MIXED`, a three-word constant of `core`, `RMFE`
(`crates/prover/keccak_gkr/src/rmfe.rs`), and Keccak's `π` and `ρ` tables (`linear_transpose`).
Each entry is a label and the bytes the pinned assembly holds under it
(`Bridge/rustc_prover/ingest/rodata-closure.py --check` compares them, entry `prove_layer` of
`rodata-contracts.json`). The labels the function only takes the address of for a panic (its
locations and messages) are not listed.

`RMFE` is the struct `Rmfe { emb, emb_lo, emb_hi, ones }` as rustc lays it out: `emb_lo`, `emb_hi`,
`emb`, `ones`, each a `u32` (`rmfeBytes`).

The four dispatches' vtables hold relocated addresses and are not byte tables: their `call` slots
are stated by `proveLayerVtables`, each a vtable label and the trampoline its slot holds.
-/

namespace ProverAsm.Statement.KeccakGkr

open NativeRustcX64 ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- Little-endian `u64`s. -/
def u64s (ws : List Nat) : List UInt8 := wordsBytes (ws.map Nat.toUInt64)

/-- Little-endian `u32`s. -/
def u32s (ws : List Nat) : List UInt8 := ws.flatMap fun w ↦ (wordBytes w.toUInt64).take 4

/-- `rmfe::byte_table(emb, shift)`: the XOR of `emb[shift + t]` over the set bits `t` of each byte. -/
def rmfeByteTable (shift : Nat) : List Nat :=
  (List.range 256).map fun b ↦
    (List.range 8).foldl (fun t k ↦ if (b >>> k) % 2 = 1 then t ^^^ rmfeEmbed.getD (shift + k) 0 else t) 0

/-- `RMFE`'s bytes: `emb_lo`, `emb_hi`, `emb`, `ones`. -/
def rmfeBytes : List UInt8 :=
  u32s (rmfeByteTable 0 ++ rmfeByteTable 8 ++ rmfeEmbed ++
    [(rmfeByteTable 0).getD 255 0 ^^^ (rmfeByteTable 8).getD 255 0])

/-- `RMFE`'s symbol. -/
def rmfeLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4rmfe4RMFE"

/-- **`prove_layer`'s constants**, as the pinned assembly holds them. -/
def proveLayerTables : List (Label × List UInt8) :=
  [(".LCPI228_0", u64s [0, 1, 2, 3]),
    (".LCPI228_1", u64s [5]), (".LCPI228_2", u64s [8]), (".LCPI228_5", u64s [3]),
    (".LCPI228_6", u64s [56]), (".LCPI228_7", u64s [6]), (".LCPI228_8", u64s [64]),
    (".LCPI228_9", u64s [32]), (".LCPI228_10", u64s [4]), (".LCPI228_11", u64s [16]),
    (".LCPI228_12", u64s [2]), (".LCPI228_13", u64s [1]), (".LCPI228_20", u64s [7]),
    (".LCPI228_34", u64s [255]),
    (".LCPI228_3", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
    (".LCPI228_14", u64s (List.replicate 4 (255 * 2 ^ 48))),
    (".LCPI228_15", u64s (List.replicate 4 (255 * 2 ^ 40))),
    (".LCPI228_16", u64s (List.replicate 4 (255 * 2 ^ 32))),
    (".LCPI228_17", u64s (List.replicate 4 (255 * 2 ^ 24))),
    (".LCPI228_18", u64s (List.replicate 4 (255 * 2 ^ 16))),
    (".LCPI228_19", u64s (List.replicate 4 (255 * 2 ^ 8))),
    (".LCPI228_22", (List.range 16).map Nat.toUInt8 ++ (List.range 16).map fun i ↦ (16 * i).toUInt8),
    (".LCPI228_23", let pc : List UInt8 := [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]; pc ++ pc),
    (".LCPI228_29", List.replicate 32 16), (".LCPI228_30", List.replicate 32 32),
    (".LCPI228_31", List.replicate 32 64), (".LCPI228_32", List.replicate 32 128),
    (".LCPI228_33", [1, 0, 0, 0]),
    (".LCPI228_35", [1]), (".LCPI228_36", [2]), (".LCPI228_37", [4]), (".LCPI228_38", [8]),
    (".LCPI228_39", [15]),
    -- `kernels::HIGH` and `kernels::LOW_MIXED`, pairs of `usize`
    (".Lanon.1c3fde9392cb6b7d548c96c127253740.145",
      u64s [0, 0, 1, 0, 0, 1, 1, 1, 2, 0, 2, 1, 0, 2, 1, 2, 2, 2]),
    (".Lanon.1c3fde9392cb6b7d548c96c127253740.146", u64s [2, 0, 2, 1, 0, 2, 1, 2]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.199", u64s [1, 0, 1]),
    (rmfeLabel, rmfeBytes)] ++ linearTables

/-- **The four dispatches' vtables**, each with the trampoline its `call` slot (offset `40`) holds:
`pack_products_buckets`', `skip_sums`', `Layer::tables`' and `Round::fold`'s. -/
def proveLayerVtables : List (Label × Label) :=
  [(".Lanon.1c3fde9392cb6b7d548c96c127253740.7",
      "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4Partj640_EIBM_AB1j_jc0_EEIBM_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedEENCINvB4_21map_reduce_with_stateBK_B2v_NCNvMs0_B1l_NtB1l_5Layer21pack_products_buckets0NCB4q_s_0NCB4q_s0_0NCB4q_s1_0E0Es_0B1n_"),
    (".Lanon.1c3fde9392cb6b7d548c96c127253740.2",
      "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul10skip_clmul9SkipBlockEINtNtBP_3vec3VecAyj7_EENCINvB4_21map_reduce_with_stateBK_B2l_NCNvMs0_NtB1n_6proverNtB3s_5Layer9skip_sumss_0NCB3m_s0_0NCB3m_s1_0NCB3m_s2_0E0Es_0B1n_"),
    (".Lanon.1c3fde9392cb6b7d548c96c127253740.8",
      "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecyEBL_ENtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4SumsENCINvB4_21map_reduce_with_stateBK_B1o_NCINvMs3_B1q_NtB1q_5Round4passBL_NCNvMs0_B1q_NtB1q_5Layer5tables0_0NCB3r_s2_0E0NvYB1o_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2U_s_0NvMs1_B1q_B1o_5mergeE0Es_0B1s_"),
    (".Lanon.1c3fde9392cb6b7d548c96c127253740.9",
      "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTuINtNtCsgFX3jaOk65H_5alloc3vec3VecyEENtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4SumsENCINvB4_21map_reduce_with_stateBK_B1m_NCINvMs3_B1o_NtB1o_5Round4passuNCNvB2V_4folds1_0NCB3n_s0_0E0NvYB1m_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2S_s_0NvMs1_B1o_B1m_5mergeE0Es_0B1q_")]

end

end ProverAsm.Statement.KeccakGkr
