module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Args
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import ProverX64V3Clmul.Mle.EvalPar.Ent

/-!
# Calls that meet the evaluators' preconditions (C1.04 to C1.06)

The memory is a process with a pool of two threads (`TwoState.dT`), RSP is `0x20100008`, and the call's data are at
`0x20001000` (the result, 24 bytes), `0x20003000` (a table of eight words) and `0x20003100` (a point of three scalars).
The table and the point are `0`. With at most 65536 bytes of stack:

- `mleEvalPar_pre_two`, `mleEval_pre_two`: the states `mPar` meet `MleEvalParPre` and `MleEvalPre`. The sizes are those
  that `mle_eval_par`'s assertions take (`ParFits`);
- `packedEq_pre_two`: `mEq` meets `PackedEqPre`; `fillTab_pre_two`: `mFill`, with one scalar, meets `FillTabPre`.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent zs)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (oodRo)
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPre ParFits mleRegions length_flatMap_E length_flatMap_K)
open ProverX64V3Clmul.Mle.FillTab (mleDisp FillTabPre stackFor)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqPre)

/-! ## The calls -/

@[expose] public section

/-- The point `(0, 0, 0)`. -/
def pt3 : List E := [0, 0, 0]

/-- The call's data: the table and the point. -/
def esM : List Ent := [(0x20003000#64, 64, (zs 8).flatMap K.toBytes), (0x20003100#64, 72, pt3.flatMap E.toBytes)]

/-- The arguments' regions. -/
def rsM : List (BitVec 64 × Nat) := [(0x20001000#64, 24), (0x20003000#64, 64), (0x20003100#64, 72)]

section
variable [Host] [End]

/-- **The call of `mle_eval_par` or `mle_eval`**: the result at RDI, the table and its length, the point and its length. -/
def mPar (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 0x20003000, rdx := 8, rcx := 0x20003100, r8 := 3 }
  dmem := dT G C esM
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- **The call of `packed_eq`**: the result at RDI, the point and its length. -/
def mEq (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 0x20003100, rdx := 3 }
  dmem := dT G C esM
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- **The call of `fill_eq_table`**: one scalar at RDI, the two scalars that it writes at RDX. -/
def mFill (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20003100, rsi := 1, rdx := 0x20003000, rcx := 2 }
  dmem := dT G C esM
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

end

public section

theorem data_mle : Data esM where
  len := by
    simp only [esM, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, length_flatMap_K, length_flatMap_E,
      List.length_replicate]
    decide
  lay := by
    show Commit.LayOk [(0x20003000#64, 64), (0x20003100#64, 72)]
    decide
  area := by
    simp only [esM, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

theorem args_place : ∀ r ∈ rsM, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ 0x200F0008 ∨ 0x20100008 + 8 ≤ r.1.toNat) := by decide

/-- The sizes are those that `mle_eval_par`'s assertions take. -/
theorem args_fit : ParFits (zs 8).length pt3.length := by
  unfold ParFits
  decide

section
variable [Host] {G C : Label → Nat} {S : Nat}

theorem args_call (hF : HostFacts G C) : ArgRegs rsM 0x200F0008 0x20100008 := arg_regs hF args_place (by unfold Apart; decide)

variable [End]

theorem stack_mle (hS : S ≤ 65536) : StackAt (mPar G C) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩

theorem table_mle : KsAt (dT G C esM) 0x20003000#64 (zs 8) :=
  ⟨by unfold NoWrap; decide, dT_holds data_mle _ List.mem_cons_self⟩

theorem point_mle : BytesAt (dT G C esM) 0x20003100#64 (pt3.flatMap E.toBytes) :=
  dT_holds data_mle _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem point_words : ProverX64V3Clmul.Mle.EqEval.EsAt (dT G C esM) 0x20003100#64 pt3 :=
  ProverX64V3Clmul.Mle.MleEval.esAt_of_flatMap (show NoWrap 0x20003100#64 (24 * 3) by unfold NoWrap; decide) point_mle

omit [End] in
/-- The regions of a call with read-only regions `ts`. -/
theorem args_kinds (hF : HostFacts G C) {ts : List (BitVec 64 × Nat)} : ∀ r ∈ rsM ++ [(itT, 1)] ++ ts,
    (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ ts := fun r h => by
  rcases List.mem_append.mp h with h | h
  · exact (List.mem_append.mp h).imp ((args_call hF).calm r) fun h => .inl (List.mem_singleton.mp h)
  · exact .inr (.inr h)

/-- **`mle_eval_par`'s precondition holds at `mPar`.** -/
theorem mleEvalPar_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    MleEvalParPre (wrt 64) S sT 2 pE wE cellW (scW C) (zs 8) pt3 (mPar G C) := by
  have hD := data_mle
  have hs : StackAt (mPar G C) S 0x200F0008 0x20100008 := stack_mle hS
  have hx := index_args (G := G) hF hT hD
  have hts : ∀ t ∈ tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel], t ∈ oodRo := fun t ht =>
    List.mem_append.mpr ((List.mem_append.mp ht).imp (List.mem_append_left _) id)
  exact ⟨rfl, show (0x20100008#64).toNat % 16 = 8 by decide, hs.rtPre hF hD rfl, pool_readyT hF hT hD, table_mle, rfl,
    point_mle, rfl, by decide, dT_mapped (A := 0x20001000) hD (by decide), hs.tables hF hD rfl fun t ht => oodTables_mem ht,
    fun v hv => vtables_at hF hD oodSlots hv, args_rodata hF hD rfl (still_ood hF) fun r h => (List.mem_append.mp h).imp (hts r) List.mem_singleton.mp, (args_call hF).regions hF hT (fun t ht => still_ood hF t (hts t ht)) hs,
    args_scratch hT (still_ood hF) fun r h => (args_kinds hF r h).imp id (Or.imp id (hts r)), args_panic hF hT hD rfl (args_kinds hF) (fun t ht => still_ood hF t (hts t ht)) hs, args_shared hF hT hD rfl (args_kinds hF) (fun t ht => still_ood hF t (hts t ht)) hs,
    fun p hp => hs.scratch hF hT hp, hx.1.1, hx.1.2, hx.2, index_at hF hD oodIndex_mem.2⟩

/-- **`mle_eval`'s precondition holds at `mPar`.** -/
theorem mleEval_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    MleEvalPre (wrt 64) S sT 2 pE wE cellW (scW C) (zs 8) pt3 (mPar G C) := by
  have hD := data_mle
  have hs : StackAt (mPar G C) S 0x200F0008 0x20100008 := stack_mle hS
  have hx := index_args (G := G) hF hT hD
  have hts : ∀ t ∈ tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel], t ∈ oodRo := fun t ht => by
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht))
      · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_right _ hw, rfl⟩, rfl⟩
    · obtain rfl := List.mem_singleton.mp ht
      exact List.mem_append_right _ List.mem_cons_self
  exact ⟨rfl, show (0x20100008#64).toNat % 16 = 8 by decide, hs.rtPre hF hD rfl, pool_readyT hF hT hD, table_mle, rfl,
    point_mle, rfl, by decide, dT_mapped (A := 0x20001000) hD (by decide), hs.tables hF hD rfl fun t ht => oodTables_mem ht,
    fun v hv => vtables_at hF hD oodSlots (List.mem_append_right _ hv), args_rodata hF hD rfl (still_ood hF) fun r h => (List.mem_append.mp h).imp (hts r) List.mem_singleton.mp,
    (args_call hF).regions hF hT (fun t ht => still_ood hF t (hts t ht)) hs, args_scratch hT (still_ood hF) fun r h => (args_kinds hF r h).imp id (Or.imp id (hts r)), args_panic hF hT hD rfl (args_kinds hF) (fun t ht => still_ood hF t (hts t ht)) hs,
    args_shared hF hT hD rfl (args_kinds hF) (fun t ht => still_ood hF t (hts t ht)) hs, fun p hp => hs.scratch hF hT hp, hx.1.1, hx.1.2, hx.2⟩

/-- **`packed_eq`'s precondition holds at `mEq`**, for the bytes that the dispatch writes. -/
theorem packedEq_pre_two {Sc : Nat} (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (hc : 160 ≤ Sc)
    (hn : 64 + stackFor 3 Sc ≤ S) :
    PackedEqPre (wrt 64) S Sc sT (mleDisp 2 pE wE cellW (scW C) sT.thr) (scW C).lines
      ((mleDisp 2 pE wE cellW (scW C) sT.thr).W (scW C).lines (mEq G C).dmem) pt3 (mEq G C) := by
  have hD := data_mle
  have h := mleEvalPar_pre_two (G := G) hF hT hS
  have hp := h.parts
  obtain ⟨h1, h1A, h32, h32a, h32A, h16, h16a, h16A⟩ := ProverX64V3Clmul.Mle.PackedEq.consts_of_parts hp
    (fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (h.2.2.2.2.2.2.2.2.2.2.1)
  have hs : StackAt (mEq G C) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩
  have arg : ∀ r ∈ mleRegions (mPar G C) (zs 8).length pt3.length, 0 < r.2 → Mapped (dT G C esM) r.1 r.2 →
      ProverX64V3Clmul.Mle.FillTab.Area S sT (mleDisp 2 pE wE cellW (scW C) sT.thr) (scW C).lines (mPar G C) r.1 r.2 := fun r hr h0 hm =>
    ProverX64V3Clmul.Mle.PackedEq.area_of_arg hp hr h0 (Nat.le_refl _) hm
  exact {
    rt := hs.rtPre hF hD rfl
    df := rfl
    rsp16 := show (0x20100008#64).toNat % 16 = 8 by decide
    hS := hn
    hSc := hc
    len := by decide
    rdx := rfl
    rAt := point_words
    rA := arg (0x20003100#64, 72) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)
      (dT_mapped (A := 0x20003100) hD (by decide))
    out := arg (0x20001000#64, 24) List.mem_cons_self (by decide) (dT_mapped (A := 0x20001000) hD (by decide))
    apOut := .inl (show Apart 0x20001000#64 24 0x20003100#64 72 by unfold Apart; decide)
    one := h1
    oneA := h1A
    s32 := h32
    s32Al := h32a
    s32A := h32A
    s16 := h16
    s16Al := h16a
    s16A := h16A
    disp := hp.dispAt
    stack := hp.stack
    there := hp.there
    dW := fun _ h => h }

/-- **`fill_eq_table`'s precondition holds at `mFill`.** -/
theorem fillTab_pre_two {Sc : Nat} (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (hc : 160 ≤ Sc)
    (hn : stackFor 1 Sc ≤ S) :
    FillTabPre (wrt 64) S Sc sT (mleDisp 2 pE wE cellW (scW C) sT.thr) (scW C).lines [0] (mFill G C) := by
  have hD := data_mle
  have h := mleEvalPar_pre_two (G := G) hF hT hS
  have hp := h.parts
  obtain ⟨h1, h1A, h32, h32a, h32A, h16, h16a, h16A⟩ := ProverX64V3Clmul.Mle.PackedEq.consts_of_parts hp
    (fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (h.2.2.2.2.2.2.2.2.2.2.1)
  have hs : StackAt (mFill G C) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩
  have arg : ∀ r ∈ mleRegions (mPar G C) (zs 8).length pt3.length, 0 < r.2 → ∀ n ≤ r.2, Mapped (dT G C esM) r.1 n →
      ProverX64V3Clmul.Mle.FillTab.Area S sT (mleDisp 2 pE wE cellW (scW C) sT.thr) (scW C).lines (mPar G C) r.1 n := fun r hr h0 n hn hm =>
    ProverX64V3Clmul.Mle.PackedEq.area_of_arg hp hr h0 hn hm
  have low : ∀ t ∈ tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel], t.1.toNat + t.2 ≤ 0x5000000 := fun t ht =>
    (ro_place hF (List.mem_append.mpr ((List.mem_append.mp ht).imp (List.mem_append_left _) id))).2
  have const : ∀ {l : Label} {bs : List UInt8} {n : Nat}, (l, bs) ∈ oodTables → n ≤ bs.length →
      Apart 0x20003000#64 48 (addrOf l) n := fun {l bs n} hl hn => by
    have := low (addrOf l, bs.length)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩)))
    refine .inr (Nat.le_trans (show (addrOf l).toNat + n ≤ 0x5000000 by dsimp only at this; omega) (by decide))
  exact {
    rt := hs.rtPre hF hD rfl
    df := rfl
    rsp16 := show (0x20100008#64).toNat % 16 = 8 by decide
    hS := hn
    hSc := hc
    rsi := rfl
    rcx := rfl
    rAt := ProverX64V3Clmul.Mle.MleEval.EsAt.take point_words 1
    rA := arg (0x20003100#64, 72) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) 24
      (by decide) (dT_mapped (A := 0x20003100) hD (by decide))
    out := arg (0x20003000#64, 64) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) 48 (by decide)
      (dT_mapped (A := 0x20003000) hD (by decide))
    apOR := fun _ => show Apart 0x20003000#64 48 0x20003100#64 24 by unfold Apart; decide
    one := h1
    oneA := h1A
    s32 := h32
    s32Al := h32a
    s32A := h32A
    s16 := h16
    s16Al := h16a
    s16A := h16A
    apOConst := ⟨const (bs := LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0)
        (by simp [oodTables, ProverX64V3Clmul.Mle.FillDbl.oneConst]) (by decide),
      const (bs := layersShuffleBytes) (by simp [oodTables, ProverX64V3Clmul.Mle.FillDbl.spill32]) (by decide),
      const (bs := reduceShuffleBytes) (by simp [oodTables, ProverX64V3Clmul.Mle.FillDbl.spill16]) (by decide)⟩
    disp := hp.dispAt
    stack := hp.stack
    there := hp.there }

end

end

#guard_axioms mleEvalPar_pre_two
#guard_axioms mleEval_pre_two
#guard_axioms packedEq_pre_two
#guard_axioms fillTab_pre_two

end ProverAsm.Witness.TwoState
