import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Blocks
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.WholeTarget
import ProverAsm.Heavy

/-!
# The arguments of `prove_balance`, and the regions of its call

`busArgs`: the arguments, by the witness and the slices. `cols_ok`: the slices have the columns' words. `arg_word`: an argument on the stack. `call_all`: regions in the frame and in different held blocks, beside constants of the linked file. `input_byte`: a byte of the call's inputs is off all that the call writes and shares.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Commit.X64.Keep (ksAt_same eq_of_inRange_one)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (Placement)

/-- **The arguments of the call**: the witness's layout and columns, the slices `V`; `inp` are the inputs' bytes and `t` is the transcript. -/
def busArgs (W : Witness) (V : Nat → BitVec 64 × Nat) (inp : BitVec 64 → Prop) (t : PsArgs) : BalanceArgs where
  L := W.layout
  cols := colsL W
  colBufs := (List.range 210).map fun i ↦ (V i).1
  inputs := inp
  ps := t

theorem busArgs_cols (W : Witness) (V : Nat → BitVec 64 × Nat) (inp : BitVec 64 → Prop) (t : PsArgs) : (busArgs W V inp t).colsA = W.cols := by
  show (((W.cols.toList.map Array.toList).map List.toArray).toArray : Array (Array K)) = W.cols
  rw [List.map_map, show List.toArray ∘ Array.toList = (id : Array K → Array K) from rfl, List.map_id]

set_option maxRecDepth 4000 in
theorem colsL_length {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness} (hW : witness? prog input e = some W) : (colsL W).length = 210 := by
  obtain ⟨κ, img, acc, h⟩ := ProverAsm.Model.OrchA.witness_cols hW
  unfold colsL
  rw [List.length_map, h]
  simp [colsOf]

/-- The lengths of the virtual columns. -/
abbrev outLen (W : Witness) (j : Nat) : Nat := ((colsL W).getD (116 + j) []).length
abbrev inLen (W : Witness) (j : Nat) : Nat := ((colsL W).getD (152 + j) []).length

/-- **Each slice is its column's**, in a memory with the bytes of the stack and of the virtual columns. -/
theorem cols_ok [Host] {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness} (hW : witness? prog input e = some W) {mx : MachineData} {own columns layout : List (BitVec 64 × Nat)} {q : BitVec 64} {stack : List K} {d d' : DataMem} {pl po pi bP bQ bC : BitVec 64}
    {bo bi : Nat → BitVec 64} (G : CommitReads mx own columns layout W q stack d pl po pi bP bQ bC bo bi) (hS : ProverAsm.Model.OrchA.StackCut stack.toArray W.stack W.layout.stackLog) (hl : stack.length = W.layout.stackLanes * 2 ^ (W.layout.stackLog - 6)) (hk : KsAt d q stack) (h0 : q ≠ 0) (h8 : q.toNat % 8 = 0)
    (hs : ∀ i < 8 * stack.length, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) (hc : OwnSame columns d d') :
    ∀ i < 210, (sliceOf W q bo (outLen W) bi (inLen W) i).2 = ((colsL W).getD i []).length ∧ (sliceOf W q bo (outLen W) bi (inLen W) i).1 ≠ 0 ∧ (sliceOf W q bo (outLen W) bi (inLen W) i).1.toNat % 8 = 0 ∧ KsAt d' (sliceOf W q bo (outLen W) bi (inLen W) i).1 ((colsL W).getD i []) := by
  intro i hi
  cases hp : W.layout.placements.getD i none with
  | some p =>
    obtain ⟨l, k⟩ := placed_words hW hS hl (ksAt_same hk hs) hp
    have hb := (honest_placed hW hp).2
    rw [← hl] at hb
    have hw := hk.1
    unfold NoWrap at hw
    have h2 := Nat.two_pow_pos p.variableCount
    have hq : 0 < q.toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
    have e : (q + BitVec.ofNat 64 (8 * p.index)).toNat = q.toNat + 8 * p.index := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * p.index < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [slice_placed hW hi hp]
    refine ⟨l.symm, fun h ↦ ?_, by rw [e]; omega, k⟩
    have := congrArg BitVec.toNat h
    rw [e] at this
    have : q.toNat + 8 * p.index = 0 := this
    omega
  | none =>
    obtain ⟨h1, h2⟩ := (virtual_iff hW hi).mp hp
    have key : ∀ {b : BitVec 64} {xs : List K}, (b ≠ 0 ∧ b.toNat % 8 = 0 ∧ KsAt d b xs ∧ ∃ n, (b, n) ∈ columns ∧ 8 * xs.length ≤ n) → b ≠ 0 ∧ b.toNat % 8 = 0 ∧ KsAt d' b xs := fun {b xs} ⟨k1, k2, k3, n, k4, k5⟩ ↦
      ⟨k1, k2, ksAt_same k3 fun j hj ↦ hc _ k4 _ (inRange_lt' (by simp only; omega))⟩
    by_cases h3 : i < 152
    · have h := key (G.outAt (i - 116) (by omega))
      rw [slice_out h1 h3]
      unfold outLen
      rw [show 116 + (i - 116) = i by omega] at h ⊢
      exact ⟨rfl, h⟩
    · have h := key (G.inAt (i - 152) (by omega))
      rw [slice_in (by omega) h2]
      unfold inLen
      rw [show 152 + (i - 152) = i by omega] at h ⊢
      exact ⟨rfl, h⟩

/-- An argument of the call on the stack. -/
theorem arg_word {mx m : MachineData} {k o v : Nat} (hr : rspOf m = xf mx 0 - BitVec.ofNat 64 8) (h : WordAt m.dmem (xf mx o) 8 v) (e : 8 * k = o + 8) : stackArg m k = v := by
  unfold stackArg
  have h1 : off (rspOf m) (8 * k) = xf mx o := by
    unfold off
    rw [hr, e, BitVec.ofNat_add, show xf mx o = xf mx 0 + BitVec.ofNat 64 o by rw [← xf_add, Nat.zero_add], BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [h1]
  exact h.2

/-! ## The regions -/

/-- The first `n` bytes of a block. -/
abbrev part (c : (BitVec 64 × Nat) × Nat) : Place := ⟨some c.1, 0, c.2⟩

theorem parts_reg (F : Nat → BitVec 64) (fr : List Place) (bs : List ((BitVec 64 × Nat) × Nat)) : (fr ++ bs.map part).map (fun p ↦ p.reg F) = fr.map (fun p ↦ p.reg F) ++ bs.map fun c ↦ (c.1.1, c.2) := by
  rw [List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun c _ ↦ ?_)
  show (c.1.1 + BitVec.ofNat 64 0, c.2) = _
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem parts_sep {fr : List Place} {bs : List ((BitVec 64 × Nat) × Nat)} (hf : ∀ p ∈ fr, p.box = none) (hp : fr.Pairwise Place.Sep) (hn : (bs.map (·.1)).Nodup) : (fr ++ bs.map part).Pairwise Place.Sep := by
  refine List.pairwise_append.mpr ⟨hp, List.pairwise_map.mpr ((List.pairwise_map.mp hn).imp fun h ↦ .inl fun e ↦ h (Option.some.inj e)), fun a ha b hb ↦ .inl ?_⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
  rw [hf a ha]
  exact (Option.some_ne_none _).symm

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {m : MachineData}

variable (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 m)
include C

/-- **Places of the frame and parts of different held blocks**, beside the linked file's constants `Ro`. -/
theorem call_all {fr : List Place} {bs : List ((BitVec 64 × Nat) × Nat)} (hf : ∀ p ∈ fr, p.box = none ∧ 0 < p.n ∧ p.lo + p.n ≤ 2888) (hp : fr.Pairwise Place.Sep) (hn : (bs.map (·.1)).Nodup) (hb : ∀ c ∈ bs, c.1 ∈ own ∧ 0 < c.2 ∧ c.2 ≤ c.1.2) {Ro : List (BitVec 64 × Nat)}
    (hx : ∀ r ∈ Ro, r ∈ proveImageAll.fixed ∧ 0 < r.2) :
    let rs := fr.map (fun p ↦ p.reg (xf mx)) ++ bs.map fun c ↦ (c.1.1, c.2)
    RegionsRo σ' m (S - 2944) (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) Ro ∧ RodataSafe σ' pool' wp' T' m.dmem Ro ∧ ScratchPre T' sc' (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ Ro) ∧
      SharedApart σ' (S - 2944) pool' wp' T' cell sc' (rs ++ [(sc'.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ Ro) m Ro ∧ PanicFree (S - 2944) (rs ++ Ro ++ sc'.regions T') m  ∧ RegionsApart Ro rs := by
  intro rs
  have hok : ∀ p ∈ fr ++ bs.map part, p.Ok own := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := hf p hp
      obtain ⟨box, lo, n⟩ := p
      simp only at h1
      subst h1
      exact ⟨h2, h3⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2, h3⟩ := hb c hc
      exact ⟨h2, h1, by simp only [Nat.zero_add]; exact h3⟩
  have e : rs = (fr ++ bs.map part).map fun p ↦ p.reg (xf mx) := (parts_reg _ _ _).symm
  rw [e]
  refine call_consts C (fun r hr ↦ ?_) ?_ hx
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨p, hok p hp, rfl⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun hx hy h ↦ h.apart C.boxes (hok _ hx) (hok _ hy)) (parts_sep (fun p hp ↦ (hf p hp).1) hp hn))

/-- **A byte of the inputs**, in the frame or in a held block that is not the transcript's: it is data memory, off the runtime's memory, the scratches, the callee's stack, the pool and its threads, `IN_TASK`, the GOT slots, and off what the call writes. -/
theorem input_byte {heap : List (BitVec 64 × Nat)} (hh : ∀ c ∈ heap, c ∈ own) {p : BitVec 64} (h : (∃ i < 2888, (1264 ≤ i ∧ i < 1336 ∨ 1896 ≤ i ∧ i < 2104) ∧ p = xf mx i) ∨ ∃ c ∈ own, c ∉ heap ∧ InRange c.1 c.2 p) :
    (m.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ ¬ InRegions (sc'.regions T') p ∧ ¬ scratchRet m (S - 2944) p ∧ ¬ (DispatchReads pool' wp' T' cell m.dmem p ∨ WorkerMem σ' wp' T' sc'.tbs m.dmem p) ∧ p ≠ tb + addrOf inTaskDtpoffLabel ∧ GotApart p 1 ∧
      ¬ InRegions ([(xf mx 0, 64), (xf mx 480, 120), (xf mx 960, 288)] ++ heap) p := by
  have H := C.home
  have K := C.start
  have hS := C.room
  have B := C.boxes
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have nat : ∀ o < 2888, (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := fun o ho ↦ H.xgf_nat (o := o) (by omega)
  have inFr : ∀ {o n : Nat}, o + n ≤ 2888 → InRange (xf mx o) n p → ∃ i, o ≤ i ∧ i < o + n ∧ p = xf mx i := fun {o n} ho hp ↦ by
    have hp' : (p - xf mx o).toNat < n := hp
    refine ⟨o + (p - xf mx o).toNat, by omega, by omega, ?_⟩
    rw [xf_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨pl, hpl, hin⟩ : ∃ pl : Place, pl.Ok own ∧ InRange (pl.reg (xf mx)).1 (pl.reg (xf mx)).2 p := by
    rcases h with ⟨i, hi, -, rfl⟩ | ⟨c, hc, -, hq⟩
    · exact ⟨⟨none, i, 1⟩, ⟨Nat.one_pos, by show i + 1 ≤ 2888; omega⟩, ProverAsm.Runtime.inRange_self Nat.one_pos⟩
    · refine ⟨part (c, c.2), ⟨(own_live K hc).2.2.2.2.1, hc, by simp⟩, ?_⟩
      show InRange (c.1 + BitVec.ofNat 64 0) c.2 p
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hL := C.places_lent (rs := [pl.reg (xf mx)]) fun r hr ↦ ⟨pl, hpl, List.mem_singleton.mp hr⟩
  have hr : InRegions [pl.reg (xf mx)] p := ⟨_, List.mem_singleton.mpr rfl, hin⟩
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := hL.now H K (by omega) hr
  have hst := (hL _ (List.mem_singleton.mpr rfl)).2 p hin
  refine ⟨?_, a1, a2, hst.2, a3, a5, fun l hl i hi hx ↦ a6 l hl i hi (eq_of_inRange_one hx).symm, fun ⟨r, hr', hq'⟩ ↦ ?_⟩
  · rcases h with ⟨i, hi, -, rfl⟩ | ⟨c, hc, -, hq⟩
    · exact K.stk_map H (H.xslot_stk (o := i) (by omega))
    · have := (own_live K hc).1
      obtain ⟨j, hj, rfl⟩ : ∃ j < c.2, p = c.1 + BitVec.ofNat 64 j := ⟨(p - c.1).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      exact this j hj
  · have hw : (∃ i < 2888, (i < 64 ∨ 480 ≤ i ∧ i < 600 ∨ 960 ≤ i ∧ i < 1248) ∧ p = xf mx i) ∨ r ∈ heap := by
      rcases List.mem_append.mp hr' with hr' | hr'
      · refine .inl ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl
        · obtain ⟨i, g1, g2, g3⟩ := inFr (o := 0) (n := 64) (by decide) hq'; exact ⟨i, by omega, by omega, g3⟩
        · obtain ⟨i, g1, g2, g3⟩ := inFr (o := 480) (n := 120) (by decide) hq'; exact ⟨i, by omega, by omega, g3⟩
        · obtain ⟨i, g1, g2, g3⟩ := inFr (o := 960) (n := 288) (by decide) hq'; exact ⟨i, by omega, by omega, g3⟩
      · exact .inr hr'
    rcases h with ⟨i, hi, hb, rfl⟩ | ⟨c, hc, hn, hq⟩ <;> rcases hw with ⟨j, hj, hb', e⟩ | hw
    · have := congrArg BitVec.toNat e
      rw [nat i hi, nat j hj] at this
      omega
    · exact B.off r (hh r hw) i hi hq'
    · rw [e] at hq
      exact B.off c hc j hj hq
    · exact hn (own_eq K hc (hh r hw) hq hq' ▸ hw)

end

#guard_axioms cols_ok
#guard_axioms call_all
#guard_axioms input_byte

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
