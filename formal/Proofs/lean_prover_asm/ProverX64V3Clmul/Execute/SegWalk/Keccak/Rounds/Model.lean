module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Frame
public import ProverAsm.Keccak.X64.Layout
import Mathlib.Tactic.Ring

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the rounds: the walks' values

The walks' checks (`Walks.lean`) are on normal forms (`ProverAsm.Keccak.X64.Norm`). This module
reads them as values:

- `st a j`: the lanes after `2 j` rounds (`keccakRC`'s first `2 j` constants), `st_succ` an
  iteration's two rounds, `st_twelve` `keccakF1600`;
- `LocVal`, `At`: a location's value at a machine state, and the lanes `a` and their parities at
  the locations `L`, `P`;
- `At.of_leaf`: a leaf whose check holds (`holdsNF`) holds the lanes the model's normal forms have;
- `round_val`, `paritiesNF_val`: the model's round in the normal form has the round's value
  (`Norm.round_rel`, `round_u64_fst`) where its atoms have the input's;
- `gLoc` and the cuts' environments: a register location's ghost is the register (`gOk`), a frame
  location's atom the frame word (`atom_eval`), the round constants' pair the constants
  (`rc_eval`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Keccak.X64 ProverAsm.Runtime
open ProverAsm.Model.Keccak (round parities u64Ops round_u64_fst keccakF1600_eq_foldl)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open ProverAsm.Statement.TranscriptTier (RcAt)

@[expose] public section

/-- The lanes after `2 j` rounds from `a`. -/
def st (a : KeccakState) (j : Nat) : KeccakState := (keccakRC.take (2 * j)).foldl roundLanes a

/-- Location `l` holds `v` at `d`, the frame at `R`. -/
def LocVal (R : BitVec 64) (d : MachineData) (v : UInt64) : Loc → Prop
  | .r r _ => d.regs.get64 r = v.toBitVec
  | .s o => WordAt d.dmem (R + BitVec.ofNat 64 o) 8 v.toNat

/-- **The lanes `a` at `L` and their parities at `P`**, at `d`. -/
structure At (R : BitVec 64) (d : MachineData) (L : Vector Loc 25) (P : Vector Loc 5)
    (a : KeccakState) : Prop where
  lanes : ∀ i (h : i < 25), LocVal R d a[i] L[i]
  pars : ∀ x (h : x < 5), LocVal R d (parities u64Ops a)[x] P[x]

/-- Iteration `j`'s pair of round constants: `RC[2 j]`, `RC[2 j + 1]`. -/
abbrev rcBase [Kraken.Labels] (j : Nat) : BitVec 64 :=
  ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 (16 * j)

/-- Each register location of `Ls` the first with its ghost, which is neither `17` nor `18`. -/
def gOk (Ls : List Loc) : Bool :=
  Ls.all fun
    | .r r j => decide (regOf Ls j = some r) && j != 17 && j != 18
    | .s _ => true

end

public section

/-! ## The model -/

theorem keccakRC_length : keccakRC.length = 24 := by decide

theorem st_zero (a : KeccakState) : st a 0 = a := rfl

/-- **An iteration's two rounds.** -/
theorem st_succ (a : KeccakState) {j : Nat} (hj : j < 12) :
    st a (j + 1) =
      roundLanes (roundLanes (st a j) (keccakRC[2 * j]'(by rw [keccakRC_length]; omega)))
        (keccakRC[2 * j + 1]'(by rw [keccakRC_length]; omega)) := by
  have h1 : 2 * j < keccakRC.length := by rw [keccakRC_length]; omega
  have h2 : 2 * j + 1 < keccakRC.length := by rw [keccakRC_length]; omega
  unfold st
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, List.take_add_one, List.take_add_one,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Twelve iterations are `keccak_f`.** -/
theorem st_twelve (a : KeccakState) : st a 12 = keccakF1600 a := by
  rw [st, keccakF1600_eq_foldl, List.take_of_length_le (by rw [keccakRC_length])]

/-! ## The normal forms' values -/

/-- A word's value as a 64-bit vector. -/
theorem ofNat_toNat_u64 (v : UInt64) : BitVec.ofNat 64 v.toNat = v.toBitVec := by
  show BitVec.ofNat 64 v.toBitVec.toNat = v.toBitVec
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Kraken.Labels] {env : Env}

/-- **The model's round in the normal form has the round's value**, where the atoms at `L` have
the lanes `a`, those at `P` their parities and region 1's `o` the round constant. -/
theorem round_val {o : Nat} {rc : UInt64} (hrc : (Sym.load 1 o 8).eval env = rc.toBitVec)
    {L : Vector Loc 25} {P : Vector Loc 5} {a : KeccakState}
    (ha : ∀ i (h : i < 25), (atomsOf L)[i].eval env = a[i].toBitVec)
    (hc : ∀ x (h : x < 5), (atomsOf P)[x].eval env = (parities u64Ops a)[x].toBitVec) :
    ∀ i (h : i < 25), (roundNF o L P)[i].eval env = (roundLanes a rc)[i].toBitVec := by
  intro i h
  have := round_rel (env := env) (show Rel env (rcNF o) rc from hrc) (out := atomsOf L)
    (out' := a) ha hc i h
  rw [round_u64_fst] at this
  rw [roundNF, ← round_nfOps_rc (rcNF o) _ _ _ rc]
  exact this

/-- The parities in the normal form have the parities' value. -/
theorem paritiesNF_val {n : Vector NF 25} {a : KeccakState}
    (ha : ∀ i (h : i < 25), n[i].eval env = a[i].toBitVec) :
    ∀ x (h : x < 5), (paritiesNF n)[x].eval env = (parities u64Ops a)[x].toBitVec :=
  rel_parities env ha .zero

/-- **A leaf's location**: a register's value, or a frame word a write stored whole, whose normal
form is `n` has `n`'s value. -/
theorem locVal_of {S : SState} {d : MachineData} (hm : Match env S d) {R : BitVec 64}
    (hb0 : env.regions[0]? = some (R - 8#64, 2808)) {l : Loc} (hl : l.inFr = true) {n : NF}
    (h : nfIs (locOut S l) n = true) {v : UInt64} (hv : n.eval env = v.toBitVec) :
    LocVal R d v l := by
  cases ho : locOut S l with
  | none => rw [ho] at h; cases h
  | some e =>
    rw [ho] at h
    have hn : toNF e = n := NF.eq_of_beq h
    have he : e.eval env = v.toBitVec := by rw [← eval_toNF env e, hn, hv]
    cases l with
    | r r j =>
      have hr : S.reg r = some e := ho
      show d.regs.get64 r = v.toBitVec
      rw [hm.regs r e hr, he]
    | s o =>
      have hof : o + 16 ≤ 2808 := of_decide_eq_true hl
      by_cases hsl : slotIs S o (slotSym S o) = true
      · have hse : slotSym S o = e := by simpa [locOut, hsl] using ho
        have hw : ∀ t < 8, findWrite 0 (o + 8 + t) S.mem = some (slotSym S o, t) := fun t ht ↦ by
          have := List.all_eq_true.1 hsl t (List.mem_range.2 ht)
          simpa using this
        have hW := Input.write_word hm hb0 (o := o + 8) (by omega) hw
        rw [Input.frame_addr, hse, he] at hW
        exact hW
      · simp [locOut, hsl] at ho

/-- **A leaf holds the lanes the normal forms have.** -/
theorem At.of_leaf {S : SState} {d : MachineData} (hm : Match env S d) {R : BitVec 64}
    (hb0 : env.regions[0]? = some (R - 8#64, 2808)) {L : Vector Loc 25} {P : Vector Loc 5}
    (hFL : ∀ i (h : i < 25), L[i].inFr = true) (hFP : ∀ x (h : x < 5), P[x].inFr = true)
    {n : Vector NF 25} (hh : holdsNF S L P n = true) {a : KeccakState}
    (ha : ∀ i (h : i < 25), n[i].eval env = a[i].toBitVec) : At R d L P a := by
  simp only [holdsNF, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at hh
  exact ⟨fun i h ↦ locVal_of hm hb0 (hFL i h) (hh.1 ⟨i, h⟩) (ha i h),
    fun x h ↦ locVal_of hm hb0 (hFP x h) (hh.2 ⟨x, h⟩) (paritiesNF_val ha x h)⟩

/-- **The lanes at `848(%rsp)`**, from a leaf whose locations `lanesL` hold the normal forms `n`. -/
theorem lanesW_of_leaf {S : SState} {d : MachineData} (hm : Match env S d) {c : OpCtx}
    (hb0 : env.regions[0]? = some (c.R - 8#64, 2808)) {n : Vector NF 25}
    (hh : (List.finRange 25).all (fun i ↦ nfIs (locOut S lanesL[i]) n[i]) = true)
    {a : KeccakState} (ha : ∀ i (h : i < 25), n[i].eval env = a[i].toBitVec) :
    LanesW c d.dmem a := fun i hi ↦ by
  have h := List.all_eq_true.1 hh ⟨i, hi⟩ (List.mem_finRange _)
  have e : lanesL[i] = .s (848 + 8 * i) := by simp [lanesL]
  have := locVal_of hm hb0 (l := lanesL[i])
    (by rw [e]; simp only [Loc.inFr, decide_eq_true_eq]; omega) h (ha i hi)
  rw [e] at this
  exact this

end

/-! ## The cuts' environments -/

section
variable [Kraken.Labels] {Ls : List Loc} {R rcb : BitVec 64} {d : MachineData} {X : Cut2}

omit [Kraken.Labels] in
/-- **A register location's ghost is the register.** -/
theorem gLoc_reg (h : gOk Ls = true) {r : Reg64} {j : Nat} (hl : Loc.r r j ∈ Ls) :
    gLoc Ls R rcb d j = d.regs.get64 r := by
  have := List.all_eq_true.1 h _ hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨h1, h17⟩, h18⟩ := this
  simp only [gLoc, h17, h18, ↓reduceIte, h1]
  rfl

omit [Kraken.Labels] in
theorem gLoc_17 : gLoc Ls R rcb d 17 = R - 8#64 := by simp [gLoc]

omit [Kraken.Labels] in
theorem gLoc_18 : gLoc Ls R rcb d 18 = rcb := by simp [gLoc]

omit [Kraken.Labels] in
/-- The frame's region. -/
theorem env_reg0 {ret : BitVec 64} (hrs : X.rs = [frameR, (18, 16)]) :
    (X.env (gLoc Ls R rcb d) d ret).regions[0]? = some (R - 8#64, 2808) := by
  show (X.rs.map fun p ↦ (gLoc Ls R rcb d p.1, p.2))[0]? = _
  rw [hrs]
  simp [frameR, gLoc_17]

omit [Kraken.Labels] in
/-- The round constants' pair. -/
theorem env_reg1 {ret : BitVec 64} (hrs : X.rs = [frameR, (18, 16)]) :
    (X.env (gLoc Ls R rcb d) d ret).regions[1]? = some (rcb, 16) := by
  show (X.rs.map fun p ↦ (gLoc Ls R rcb d p.1, p.2))[1]? = _
  rw [hrs]
  simp [gLoc_18]

/-- **A location's atom** in a cut's environment has the location's value. -/
theorem atom_eval {ret : BitVec 64} (hrs : X.rs = [frameR, (18, 16)]) (hg : gOk Ls = true)
    {l : Loc} (hl : l ∈ Ls) {v : UInt64} (hv : LocVal R d v l) :
    l.atom.eval (X.env (gLoc Ls R rcb d) d ret) = v.toBitVec := by
  cases l with
  | r r j =>
    show gLoc Ls R rcb d j = v.toBitVec
    rw [gLoc_reg hg hl]
    exact hv
  | s o =>
    have hv' : WordAt d.dmem (R + BitVec.ofNat 64 o) 8 v.toNat := hv
    show (X.env (gLoc Ls R rcb d) d ret).load 0 (o + 8) 8 = v.toBitVec
    rw [ProverX64V3Clmul.Execute.LoopEnv.load_of_wordAt (Env.base_eq (env_reg0 hrs))
      (ProverX64V3Clmul.Execute.SegWalk.FrameAddress.frameW hv'), ofNat_toNat_u64]

/-- **The atoms at `L` have the lanes `a`, those at `P` their parities.** -/
theorem At.atoms {ret : BitVec 64} (hrs : X.rs = [frameR, (18, 16)]) (hg : gOk Ls = true)
    {L : Vector Loc 25} {P : Vector Loc 5} (hL : ∀ i (h : i < 25), L[i] ∈ Ls)
    (hP : ∀ x (h : x < 5), P[x] ∈ Ls) {a : KeccakState} (A : At R d L P a) :
    (∀ i (h : i < 25), (atomsOf L)[i].eval (X.env (gLoc Ls R rcb d) d ret) = a[i].toBitVec) ∧
      ∀ x (h : x < 5),
        (atomsOf P)[x].eval (X.env (gLoc Ls R rcb d) d ret) = (parities u64Ops a)[x].toBitVec :=
  ⟨fun i h ↦ by simpa [atomsOf, NF.eval] using atom_eval hrs hg (hL i h) (A.lanes i h),
    fun x h ↦ by simpa [atomsOf, NF.eval] using atom_eval hrs hg (hP x h) (A.pars x h)⟩

/-- **The round constants' pair** of iteration `j` at region 1: `RC[2 j]` at `0`, `RC[2 j + 1]`
at `8`. -/
theorem rc_eval {ret : BitVec 64} (hrs : X.rs = [frameR, (18, 16)]) (hRc : RcAt d.dmem) {j t : Nat}
    (ht : 2 * j + t < 24) :
    (Sym.load 1 (8 * t) 8).eval (X.env (gLoc Ls R (rcBase j) d) d ret) =
      (keccakRC[2 * j + t]'(by rw [keccakRC_length]; exact ht)).toBitVec := by
  have hw := WalkMem.rcWords_of_rcAt hRc (2 * j + t) (by rw [keccakRC_length]; exact ht)
  have e : rcBase j + BitVec.ofNat 64 (8 * t) =
      ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 (8 * (2 * j + t)) := by
    rw [rcBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    ring
  rw [← e] at hw
  show (X.env _ d ret).load 1 (8 * t) 8 = _
  rw [ProverX64V3Clmul.Execute.LoopEnv.load_of_wordAt (Env.base_eq (env_reg1 hrs)) hw,
    ofNat_toNat_u64]

end

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds
