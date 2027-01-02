module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverAsm.Model.Shim.Main
import ProverAsm.Heavy

/-!
# The programs that `start` makes, by their content

`StartProgram x p` says that the model of the shim's `start` returns `p`, up to the order of its hint map, on some areas that spell `x`. A caller of `cpu::prove` in Rust has no such areas. **`startProgram_iff`**: for a valid input, `StartProgram x p` holds
exactly when

- `ProgramOf x p`: the instructions of `p` are the statement's with their operands as exponents, its hint map has the nonempty lists of `x`'s hints in any order, `main`'s frame, the witness and the public input are `x`'s, and the stacked bytecode is
  the one of the instructions;
- `Spelled x`: there are areas that spell `x`, with counts below `2 ^ 32`. This is on `x` alone: no memory has to hold them.

For the converse the model must return on some oracle. Where no allocation is refused, it never ends with `ALLOC_FAILED` (`Quiet`), and `decode_okOr` leaves nothing else.
-/

namespace ProverX64V3Clmul.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Shim ProverAsm.Model.Execute ProverAsm.Statement ProverAsm.Model.End

@[expose] public section

/-- **`p` is the program of `x`, by its content.** -/
structure ProgramOf (x : Input) (p : ProverAsm.Model.Shim.Program) : Prop where
  prog : p.decoded.prog.map Op.toIsa = (List.finRange (2 ^ x.prog.logSize)).map x.prog.instructions
  fits : ∀ op ∈ p.decoded.prog, op.Fits
  hints : p.decoded.hints.Perm ((x.adv.hints.filter (!·.2.isEmpty)).map fun e ↦ (e.1, e.2.map RHint.ofExec))
  frame : p.decoded.mainFrame = x.adv.mainFrame
  witness : p.decoded.witness = x.adv.streams
  input : p.decoded.publicInput = (x.input.word0, x.input.word1)
  stacked : p.stacked = stackBytecode (p.decoded.prog.map fun op ↦ (encode op).getD [])

/-- **Areas can spell `x`**, each with fewer than `2 ^ 32` elements. -/
def Spelled (x : Input) : Prop :=
  x.adv.mainFrame < 2 ^ 32 ∧ ∃ A : Areas, Encodes x A ∧ A.instructions.length < 2 ^ 32 ∧ A.hints.length < 2 ^ 32 ∧ A.armSizes.length < 2 ^ 32 ∧ (nameBytes A.names).length < 2 ^ 32 ∧
    A.names.length < 2 ^ 32 ∧ A.streams.length < 2 ^ 32 ∧ A.entries.length < 2 ^ 32 ∧ A.values.length < 2 ^ 32

end

/-! ## No refusal, no `ALLOC_FAILED` -/

/-- `m` does not end with `ALLOC_FAILED` where no allocation is refused, and then asks nothing more. -/
def Quiet {α : Type} (m : Dec α) : Prop := (∀ s, m [] = .error s → s ≠ allocFailed) ∧ ∀ v o, m [] = .ok (v, o) → o = []

theorem Quiet.pure {α : Type} (v : α) : Quiet (Pure.pure v : Dec α) :=
  ⟨fun _ h ↦ (by cases h), fun _ _ h ↦ (by cases h; rfl)⟩

theorem Quiet.fail {α : Type} {s : Nat} (h : s ≠ allocFailed) : Quiet (ProverAsm.Model.Shim.fail s : Dec α) :=
  ⟨fun _ e ↦ (by cases e; exact h), fun _ _ e ↦ (by cases e)⟩

theorem Quiet.reserve : Quiet ProverAsm.Model.Shim.reserve :=
  ⟨fun _ h ↦ (by cases h), fun _ _ h ↦ (by cases h; rfl)⟩

theorem Quiet.bind {α β : Type} {m : Dec α} {f : α → Dec β} (hm : Quiet m) (hf : ∀ a, Quiet (f a)) : Quiet (m >>= f) := by
  have hb : (m >>= f) [] = (m []).bind fun p ↦ f p.1 p.2 := rfl
  cases h : m [] with
  | error s =>
    rw [h] at hb
    exact ⟨fun _ e ↦ (by rw [hb] at e; cases e; exact hm.1 _ h), fun _ _ e ↦ (by rw [hb] at e; cases e)⟩
  | ok p =>
    obtain ⟨a, o⟩ := p
    obtain rfl := hm.2 a o h
    rw [h] at hb
    exact ⟨fun s e ↦ (hf a).1 s (hb.symm.trans e), fun v o e ↦ (hf a).2 v o (hb.symm.trans e)⟩

/-- An `Except` part does not end with `ALLOC_FAILED`. -/
@[expose] public def QuietE {α : Type} (e : Except Nat α) : Prop := ∀ s, e = .error s → s ≠ allocFailed

theorem QuietE.pure {α : Type} (v : α) : QuietE (Pure.pure v : Except Nat α) := fun _ h ↦ by cases h

theorem QuietE.throw {α : Type} : QuietE (throw badInput : Except Nat α) := fun _ h ↦ by cases h; decide

theorem QuietE.bind {α β : Type} {m : Except Nat α} {f : α → Except Nat β} (hm : QuietE m) (hf : ∀ a, QuietE (f a)) : QuietE (m >>= f) := by
  cases h : m with
  | error s => exact fun _ e ↦ (by cases e; exact hm _ h)
  | ok a => exact hf a

theorem QuietE.lift {α : Type} {e : Except Nat α} (h : QuietE e) : Quiet (liftM e : Dec α) := by
  cases he : e with
  | error s => exact ⟨fun _ e' ↦ (by cases e'; exact h _ he), fun _ _ e' ↦ (by cases e')⟩
  | ok a => exact Quiet.pure a

theorem QuietE.u32 (w : Nat) : QuietE (u32Of w : Except Nat Nat) := by
  unfold u32Of
  split
  · exact .pure _
  · exact .throw

theorem Quiet.u32 (w : Nat) : Quiet (u32Of w : Dec Nat) := by
  unfold u32Of
  split
  · exact .pure _
  · exact .fail (by decide)

theorem QuietE.mapM {α β : Type} {f : α → Except Nat β} (h : ∀ a, QuietE (f a)) : ∀ l : List α, QuietE (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ ↦ (QuietE.mapM h l).bind fun _ ↦ .pure _

theorem Quiet.mapM {α β : Type} {f : α → Dec β} (h : ∀ a, Quiet (f a)) : ∀ l : List α, Quiet (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ ↦ (Quiet.mapM h l).bind fun _ ↦ .pure _

/-- One step through a decoder's text. -/
macro "quiet_step" : tactic => `(tactic| first
  | exact Quiet.pure _ | exact Quiet.reserve | exact Quiet.fail (by decide) | exact Quiet.u32 _ | exact Quiet.mapM Quiet.u32 _
  | exact QuietE.pure _ | exact QuietE.throw | exact QuietE.u32 _
  | refine Quiet.bind ?_ fun _ ↦ ?_ | refine QuietE.bind ?_ fun _ ↦ ?_ | split)

theorem quiet_flags (w : Nat) : QuietE (decodeFlags w) := by
  unfold decodeFlags
  dsimp only
  repeat' quiet_step

public theorem quiet_op (rec : List Nat) : QuietE (decodeOp rec) := by
  unfold decodeOp
  dsimp only
  repeat' first | exact quiet_flags _ | quiet_step

theorem quiet_area (p c a : Nat) : Quiet (area p c a) := by
  unfold area
  repeat' quiet_step

theorem quiet_dest (k o : Nat) : Quiet (bitsDest k o) := by
  unfold bitsDest
  repeat' quiet_step

theorem quiet_name (names : List String) (i : Nat) : Quiet (nameAt names i) := by
  unfold nameAt
  repeat' quiet_step

theorem quiet_unused (rec : List Nat) (n : Nat) : Quiet (unused rec n) := by
  unfold unused
  repeat' quiet_step

theorem quiet_hint (rec : List Nat) (names : List String) (arms : List Nat) : Quiet (decodeHint rec names arms) := by
  unfold decodeHint
  dsimp only
  repeat' first | exact quiet_name _ _ | exact quiet_dest _ _ | exact quiet_unused _ _ | quiet_step

theorem quiet_pcs (len : Nat) : ∀ (rs : List (List Nat)) (last : Option Nat) (n : Nat), Quiet (checkPcs len rs last n)
  | [], _, _ => .pure _
  | r :: rs, last, n => by
    rw [checkPcs]
    repeat' first | exact quiet_pcs len rs _ _ | quiet_step

theorem quiet_hints (names : List String) : ∀ (rs : List (List Nat)) (arms : List Nat), Quiet (decodeHints names rs arms)
  | [], _ => .pure _
  | r :: rs, arms => by
    rw [decodeHints]
    repeat' first | exact quiet_hint _ _ _ | exact quiet_hints names rs _ | quiet_step

theorem quiet_group (names : List String) : ∀ (fuel : Nat) (m : List (Nat × List RHint)) (rs : List (List Nat)) (arms : List Nat), Quiet (groupHints names m rs arms fuel)
  | _, _, [], _ => by rw [groupHints]; exact .pure _
  | 0, _, _ :: _, _ => by rw [groupHints]; exact .pure _
  | fuel + 1, m, r :: rs, arms => by
    rw [groupHints]
    repeat' first | exact quiet_hints _ _ _ | exact quiet_group names fuel _ _ _ | quiet_step

theorem quiet_names : ∀ (ns : List Nat) (rest : List UInt8) (acc : List String), Quiet (decodeNames ns rest acc)
  | [], _, _ => by
    rw [decodeNames]
    repeat' quiet_step
  | n :: ns, rest, acc => by
    rw [decodeNames]
    repeat' first | exact quiet_names ns _ _ | quiet_step

theorem quiet_entries : ∀ (ls : List Nat) (vs : List (List Nat)), Quiet (decodeEntries ls vs)
  | [], _ => .pure _
  | l :: ls, vs => by
    rw [decodeEntries]
    repeat' first | exact quiet_entries ls _ | quiet_step

theorem quiet_streams (names : List String) : ∀ (ss : List (Nat × Nat)) (es : List Nat) (vs : List (List Nat)), Quiet (decodeStreams names ss es vs)
  | [], _, _ => .pure _
  | (n, k) :: ss, es, vs => by
    rw [decodeStreams]
    repeat' first | exact quiet_name _ _ | exact quiet_entries _ _ | exact quiet_streams names ss _ _ | quiet_step

/-- **Where no allocation is refused, `start` does not end with `ALLOC_FAILED`.** -/
theorem quiet_start (hd : Header) (c : Contents) : Quiet (start hd c) := by
  unfold start decode programNew encodeAll
  dsimp only
  repeat' first
    | exact quiet_area _ _ _ | exact quiet_names _ _ _ | exact quiet_pcs _ _ _ _ | exact quiet_group _ _ _ _ _ | exact quiet_streams _ _ _ _
    | exact QuietE.lift (QuietE.mapM quiet_op _) | refine Quiet.mapM (fun _ ↦ ?_) _ | quiet_step

/-! ## One instruction has one operand list -/

theorem pow_cancel {a b : Nat} (ha : a < 2 ^ 28) (hb : b < 2 ^ 28) (h : (g : K) ^ a = g ^ b) : a = b := by
  have := congrArg Exec.offOf h
  rw [offOf_pow gInj ha, offOf_pow gInj hb] at this
  exact Option.some.inj this

theorem toIsa_inj : ∀ {a b : Op}, a.Fits → b.Fits → a.toIsa = b.toIsa → a = b := by
  intro a b ha hb h
  cases a <;> cases b <;> simp only [Op.toIsa, LeanIsaInstruction.xor.injEq, LeanIsaInstruction.mulNative.injEq, LeanIsaInstruction.setConstant.injEq, LeanIsaInstruction.deref.injEq,
    LeanIsaInstruction.jump.injEq, LeanIsaInstruction.keccak.injEq, reduceCtorEq] at h <;> simp only [Op.Fits] at ha hb
  case xor => rw [pow_cancel ha.1 hb.1 h.1, pow_cancel ha.2.1 hb.2.1 h.2.1, pow_cancel ha.2.2 hb.2.2 h.2.2]
  case mul => rw [pow_cancel ha.1 hb.1 h.1, pow_cancel ha.2.1 hb.2.1 h.2.1, pow_cancel ha.2.2 hb.2.2 h.2.2]
  case jump => rw [pow_cancel ha.1 hb.1 h.1, pow_cancel ha.2.1 hb.2.1 h.2.1, pow_cancel ha.2.2 hb.2.2 h.2.2]
  case set => rw [pow_cancel ha hb h.1, h.2]
  case deref => rw [pow_cancel ha.1 hb.1 h.1, pow_cancel ha.2.1 hb.2.1 h.2.1, pow_cancel ha.2.2 hb.2.2 h.2.2.1, h.2.2.2]
  case keccak m t b8 c o y f m' t' b8' c' o' y' f' =>
    obtain ⟨hm, ht, hb8, hc, ho, hy0, hy1⟩ := ha
    obtain ⟨hm', ht', hb8', hc', ho', hy0', hy1'⟩ := hb
    obtain ⟨e1, e2, e3, e4, e5, e6, rfl⟩ := h
    have f0 := pow_cancel (hm 0) (hm' 0) (congrFun e1 0)
    have f1 := pow_cancel (hm 1) (hm' 1) (congrFun e1 1)
    have f2 := pow_cancel (hm 2) (hm' 2) (congrFun e1 2)
    have f3 := pow_cancel (hm 3) (hm' 3) (congrFun e1 3)
    have g0 := pow_cancel (by omega) (by omega) (congrFun e6 0)
    have g1 := pow_cancel (by omega) (by omega) (congrFun e6 1)
    obtain rfl : m = m' := Vector.ext fun i hi ↦ by
      rcases i with _ | _ | _ | _ | i
      · exact f0
      · exact f1
      · exact f2
      · exact f3
      · omega
    obtain rfl : y = y' := Vector.ext fun i hi ↦ by
      rcases i with _ | _ | i
      · exact g0
      · exact g1
      · omega
    rw [pow_cancel (by omega) (by omega) e2, pow_cancel hb8 hb8' e3, pow_cancel (by omega) (by omega) e4, pow_cancel ho ho' e5]

theorem ops_inj : ∀ {as bs : List Op}, (∀ a ∈ as, a.Fits) → (∀ b ∈ bs, b.Fits) → as.map Op.toIsa = bs.map Op.toIsa → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | a :: as, b :: bs, ha, hb, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [toIsa_inj (ha a (by simp)) (hb b (by simp)) h.1, ops_inj (fun x hx ↦ ha x (by simp [hx])) (fun x hx ↦ hb x (by simp [hx])) h.2]

/-! ## The program of `start` -/

/-- What `start` returns on areas that spell `x`, but where an allocation is refused, is `x`'s program by its content. -/
theorem start_program {x : Input} {A : Areas} (hv : ValidInput x) (he : Encodes x A) (hmf : x.adv.mainFrame < 2 ^ 32) {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : AreaOk pI A.instructions.length 8) (hH : AreaOk pH A.hints.length 8) (hA : AreaOk pA A.armSizes.length 8) (hNB : AreaOk pNB (nameBytes A.names).length 1)
    (hNL : AreaOk pNL A.names.length 8) (hS : AreaOk pS A.streams.length 8) (hE : AreaOk pE A.entries.length 8) (hV : AreaOk pV A.values.length 8) :
    ∃ p, OkOr (start (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A)) p ∧ ProgramOf x p := by
  obtain ⟨hs, ops, hperm, -, hmap, hfits, -, hok⟩ := decode_okOr gInj hv he hmf hI hH hA hNB hNL hS hE hV
  have hlen : ops.length = 2 ^ x.prog.logSize := by simpa using congrArg List.length hmap
  refine ⟨⟨⟨ops, hs.map fun e ↦ (e.1, e.2.map RHint.ofExec), x.adv.mainFrame, x.adv.streams, (x.input.word0, x.input.word1)⟩, stackBytecode (ops.map fun op ↦ (encode op).getD [])⟩, ?_,
    ⟨hmap, hfits, hperm.map _, rfl, rfl, rfl, rfl⟩⟩
  unfold start
  exact hok.bind ((programNew_okOr hlen hv.1).bind (OkOr.pure _))

/-- Two programs of `x` differ in the order of the hint map only. -/
theorem ProgramOf.perm {x : Input} {p q : ProverAsm.Model.Shim.Program} (hp : ProgramOf x p) (hq : ProgramOf x q) : HintPerm p q := by
  obtain ⟨⟨o1, h1, f1, w1, i1⟩, s1⟩ := p
  obtain ⟨⟨o2, h2, f2, w2, i2⟩, s2⟩ := q
  obtain rfl : o1 = o2 := ops_inj hp.fits hq.fits (hp.prog.trans hq.prog.symm)
  obtain rfl : f1 = f2 := hp.frame.trans hq.frame.symm
  obtain rfl : w1 = w2 := hp.witness.trans hq.witness.symm
  obtain rfl : i1 = i2 := hp.input.trans hq.input.symm
  obtain rfl : s1 = s2 := hp.stacked.trans hq.stacked.symm
  exact ⟨h2, hq.hints.trans hp.hints.symm, rfl⟩

theorem ProgramOf.of_perm {x : Input} {p q : ProverAsm.Model.Shim.Program} (hp : ProgramOf x p) (h : HintPerm p q) : ProgramOf x q := by
  obtain ⟨hs, hperm, rfl⟩ := h
  exact ⟨hp.prog, hp.fits, hperm.trans hp.hints, hp.frame, hp.witness, hp.input, hp.stacked⟩

public section

/-- **The programs that `start` makes from a valid input are the ones with its content**, if areas can spell the input. -/
theorem startProgram_iff {x : Input} {p : ProverAsm.Model.Shim.Program} (hv : ValidInput x) : StartProgram x p ↔ Spelled x ∧ ProgramOf x p := by
  constructor
  · rintro ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc, hmf, ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩, q, hq, hperm⟩
    obtain ⟨p', hok, hp'⟩ := start_program hv henc hmf hI hH hA hNB hNL hS hE hV
    have hpq : q = p' := by
      unfold startRun at hq
      rcases hok o with ⟨o', h⟩ | h
      · rw [StateT.run'_eq] at hq
        simp only [StateT.run, h] at hq
        exact (Except.ok.inj hq).symm
      · rw [StateT.run'_eq] at hq
        simp only [StateT.run, h] at hq
        cases hq
    subst hpq
    exact ⟨⟨hmf, A, henc, hI.1, hH.1, hA.1, hNB.1, hNL.1, hS.1, hE.1, hV.1⟩, hp'.of_perm hperm⟩
  · rintro ⟨⟨hmf, A, henc, h1, h2, h3, h4, h5, h6, h7, h8⟩, hp⟩
    have ok : ∀ {n : Nat}, n < 2 ^ 32 → AreaOk 8 n 8 := fun h ↦ ⟨h, fun _ ↦ ⟨by decide, by decide⟩⟩
    have ok1 : AreaOk 8 (nameBytes A.names).length 1 := ⟨h4, fun _ ↦ ⟨by decide, by decide⟩⟩
    obtain ⟨p', hok, hp'⟩ := start_program hv henc hmf (ok h1) (ok h2) (ok h3) ok1 (ok h5) (ok h6) (ok h7) (ok h8)
    refine ⟨A, 8, 8, 8, 8, 8, 8, 8, 8, [], henc, hmf, ⟨ok h1, ok h2, ok h3, ok1, ok h5, ok h6, ok h7, ok h8⟩, p', ?_, hp'.perm hp⟩
    unfold startRun
    rcases hok [] with ⟨o', h⟩ | h
    · rw [StateT.run'_eq]
      simp only [StateT.run, h]
      rfl
    · exact absurd rfl ((quiet_start _ _).1 _ h)

end

end ProverX64V3Clmul.Shim

#guard_axioms ProverX64V3Clmul.Shim.startProgram_iff
