module

public import ProverAsm.Contract.Prove.ScalarsSite
public import ProverAsm.Transcript.X64Tier.Draw
public import ProverAsm.Transcript.X64Tier.ObserveSite.PsSteps
import ProverAsm.Heavy

/-!
# A run of `add_scalar` calls and the challenge after it: the proof, for any frame

A fragment is a code, its site `s` and the directives of its calls. What the proof needs of the code is one decidable
check for each call:

- `addCheck`: the walk from one call to the next ends at `add_scalar` with the `ProverState` in RDI and a frame slot in
  RSI, has written the return slot alone and has left the registers as the call's map says;
- `drawCheck`: the walk after the last scalar ends at `duplex` with the challenge's slot in RDI and the `ProverState` in
  RSI, and has written the return slot and the `ground`'s tag, which was `0` before, alone.

`scalars_spec`: from these checks and the contracts of `add_scalar` and `duplex`, the fragment meets `ScalarsPre` to
`ScalarsPost`, or stops in the allocator.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.AddScalarSite
open ProverAsm.Contract.ScalarsSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

/-! ## The checks -/

/-- A value as the walks' ghosts name it: 19 the `ProverState`'s address, `40 + o` the word in the slot `o`, 30
`free`'s address, a register's own index its value at the start. -/
@[expose] def symOf : Val → Sym
  | .ps => .var 19
  | .own r => .var r.idx
  | .frame o => .ptr 0 ((o + 8 : Nat) : Int)
  | .slot o => .var (40 + o)
  | .free => .var 30

/-- **A cut of the fragment** at `i`, the registers holding `R`, the next call returning at `ret`: region 0 the callee's
return slot and the frame, region 1 the first word of the `ProverState`, the `ground`'s tag, which is `0`, region 2
`free`'s GOT slot. -/
@[expose] def cA (s : ScalarsSite) (R : List (Reg64 × Val)) (i ret : Nat) : Cut2 where
  i := i
  rs := [(17, s.frame + 8), (19, 8), (29, 8)]
  regs := (.rsp, .ptr 0 8) :: R.map fun q => (q.1, symOf q.2)
  words := [⟨0, s.psSlot + 8, 8, .var 19⟩, ⟨1, 0, 8, .lit 0⟩, ⟨2, 0, 8, .var 30⟩] ++
    s.slots.map fun o => ⟨0, o + 8, 8, .var (40 + o)⟩
  aliases := [(.var 19, 1, 0)]
  labels := [(gotLabel "free", 2)]
  ro := [2]
  ret := ret

/-- The registers of a state by their index. -/
@[expose] def regGhost (m : MachineData) (j : Nat) : BitVec 64 :=
  (([.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg64).find?
    fun r => r.idx == j).elim 0 (reg m)

/-- The ghosts of the fragment's cuts, from its start's state `m`. -/
@[expose] def ghostsA [Kraken.Labels] (m : MachineData) (ps : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then Fragment.fragBase m else if j = 19 then ps else if j = 29 then gotAddr "free" else
    if j = 30 then (Kraken.Labels.label! "free").toBitVec else
      if 40 ≤ j then BitVec.ofNat 64 (frameWord m (j - 40)) else regGhost m j

/-- Each register of `R` is callee-saved and holds its value in the walk's state. -/
@[expose] def regsOk (Sy : SState) (R : List (Reg64 × Val)) : Bool :=
  R.all fun q => calleeSaved q.1 && Sy.reg q.1 == some (symOf q.2)

/-- **The walk to a call of `add_scalar`** from `i`, the scalar at `o(%rsp)`, the call returning at `j`, the
registers `R` at `i` and `R'` at the call. -/
@[expose] def addCheck (code : List Directive) (s : ScalarsSite) (R : List (Reg64 × Val)) (i o j : Nat)
    (R' : List (Reg64 × Val)) : Bool :=
  match run code [] [j] i (cA s R i j).S with
  | some [⟨_, Sy, .call l j'⟩] => l == addScalarSym && j' == j && Sy.reg .rdi == some (.var 19) &&
      Sy.reg .rsi == some (.ptr 0 ((o + 8 : Nat) : Int)) && Sy.reg .rsp == some (.ptr 0 0) &&
      writesWithin Sy [(0, 0, 8)] && regsOk Sy R'
  | _ => false

/-- **The walks to a run of calls** from `i` with the registers `R`: each call with its scalar's offset, its return and
the registers after it. -/
@[expose] def addsCheck (code : List Directive) (s : ScalarsSite) :
    List (Reg64 × Val) → Nat → List (Nat × Nat × List (Reg64 × Val)) → Bool
  | _, _, [] => true
  | R, i, (o, j, R') :: cs => addCheck code s R i o j R' && addsCheck code s R' j cs

/-- Where a run of calls ends. -/
@[expose] def lastAt : Nat → List (Nat × Nat × List (Reg64 × Val)) → Nat
  | i, [] => i
  | _, (_, j, _) :: cs => lastAt j cs

/-- The registers where it ends. -/
@[expose] def lastRegs : List (Reg64 × Val) → List (Nat × Nat × List (Reg64 × Val)) → List (Reg64 × Val)
  | R, [] => R
  | _, (_, _, R') :: cs => lastRegs R' cs

/-- **The walk to the call of `duplex`** from `i`, the call returning at `j`. -/
@[expose] def drawCheck (code : List Directive) (jt : List (Nat × Nat)) (s : ScalarsSite)
    (R : List (Reg64 × Val)) (i j : Nat) : Bool :=
  match run code jt [j] i (cA s R i j).S with
  | some [⟨_, Sy, .call l j'⟩] => l == duplexSym && j' == j && Sy.reg .rdi == some (.ptr 0 ((s.out + 8 : Nat) : Int)) &&
      Sy.reg .rsi == some (.var 19) && Sy.reg .rsp == some (.ptr 0 0) &&
      writesWithin Sy [(0, 0, 8), (1, 0, 8)] &&
      ((List.range 8).all fun t => findWrite 1 t Sy.mem == some (.lit 0, t)) && regsOk Sy s.final
  | _ => false

theorem regsOk_get {Sy : SState} {R : List (Reg64 × Val)} (h : regsOk Sy R = true) :
    ∀ q ∈ R, calleeSaved q.1 = true ∧ Sy.reg q.1 = some (symOf q.2) := fun q hq => by
  have := List.all_eq_true.mp h q hq
  simpa only [Bool.and_eq_true, beq_iff_eq] using this

theorem addCheck_run {code : List Directive} {s : ScalarsSite} {R R' : List (Reg64 × Val)} {i o j : Nat}
    (h : addCheck code s R i o j R' = true) :
    ∃ cs Sy, run code [] [j] i (cA s R i j).S = some [⟨cs, Sy, .call addScalarSym j⟩] ∧
      Sy.reg .rdi = some (.var 19) ∧ Sy.reg .rsi = some (.ptr 0 ((o + 8 : Nat) : Int)) ∧
      Sy.reg .rsp = some (.ptr 0 0) ∧ writesWithin Sy [(0, 0, 8)] = true ∧
      ∀ q ∈ R', calleeSaved q.1 = true ∧ Sy.reg q.1 = some (symOf q.2) := by
  unfold addCheck at h
  split at h
  · rename_i cs Sy l j' hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨cs, Sy, hw, h1, h2, h3, h4, regsOk_get h5⟩
  · cases h

theorem drawCheck_run {code : List Directive} {jt : List (Nat × Nat)} {s : ScalarsSite} {R : List (Reg64 × Val)}
    {i j : Nat} (h : drawCheck code jt s R i j = true) :
    ∃ cs Sy, run code jt [j] i (cA s R i j).S = some [⟨cs, Sy, .call duplexSym j⟩] ∧
      Sy.reg .rdi = some (.ptr 0 ((s.out + 8 : Nat) : Int)) ∧ Sy.reg .rsi = some (.var 19) ∧
      Sy.reg .rsp = some (.ptr 0 0) ∧ writesWithin Sy [(0, 0, 8), (1, 0, 8)] = true ∧
      (∀ t < 8, findWrite 1 t Sy.mem = some (.lit 0, t)) ∧
      ∀ q ∈ s.final, calleeSaved q.1 = true ∧ Sy.reg q.1 = some (symOf q.2) := by
  unfold drawCheck at h
  split at h
  · rename_i cs Sy l j' hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨cs, Sy, hw, h1, h2, h3, h4, fun t ht => ?_, regsOk_get h6⟩
    have := List.all_eq_true.mp h5 t (List.mem_range.mpr ht)
    simpa only [beq_iff_eq] using this
  · cases h

/-! ## The cuts hold -/

section
variable [Kraken.Labels] {s : ScalarsSite} {rt : Runtime} {S : Nat} {σ : RtState} {sponge sponge' : Sponge}
  {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap} {ps : BitVec 64}
  {m m0 d : MachineData} {R : List (Reg64 × Val)}

/-- A register's ghost is its value. -/
theorem ghostsA_reg (m : MachineData) (ps : BitVec 64) (r : Reg64) : ghostsA m ps r.idx = reg m r := by
  cases r <;> rfl

/-- **What a cut takes from the fragment's start** `m0` in a state `m`: RSP, the registers `R`, the slots' words. -/
structure Held [Kraken.Labels] (s : ScalarsSite) (R : List (Reg64 × Val)) (ps : BitVec 64) (m0 m : MachineData) :
    Prop where
  rsp : rspOf m = rspOf m0
  regs : ∀ q ∈ R, reg m q.1 = q.2.at m0 ps
  slots : ∀ o ∈ s.slots, o + 8 ≤ s.frame ∧ ∀ i < 8, m.dmem.get? (frameAt m0 (o + i)) = m0.dmem.get? (frameAt m0 (o + i))

/-- `free`'s GOT slot, off a region that `GotApart` keeps off the slots. -/
theorem got_apart {b : BitVec 64} {n : Nat} (hn : 0 < n) (hb : NoWrap b n) (hg : NoWrap (gotAddr "free") 8)
    (h : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange b n (gotAddr l + BitVec.ofNat 64 i)) :
    Apart b n (gotAddr "free") 8 :=
  Fragment.apart_of_disjoint hn (by decide) hb hg fun q h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h2
    exact h "free" (by simp [runtimeSyms]) i hi h1

/-- A frame slot's address, as a walk computes it. -/
theorem slot_eval {env : Env} (hb0 : env.base 0 = Fragment.fragBase m) (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = frameAt m o := by
  show env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [hb0, BitVec.ofInt_natCast, Init.frag_at m (by omega), Nat.add_sub_cancel]

end

section
variable [Host] {s : ScalarsSite} {rt : Runtime} {S : Nat} {σ : RtState} {sponge sponge' : Sponge}
  {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap} {ps : BitVec 64}
  {m m0 d : MachineData} {R : List (Reg64 × Val)}

/-- **The walks' environment at a cut of the fragment**: its regions are well-formed and the state matches. -/
theorem cA_facts (h1 : SiteAt s.site rt S σ sponge proof openings h ps m) (hS : 8 ≤ S)
    (hh : Held s R ps m0 m) (k i ret : Nat) {g : Nat → BitVec 64} (hge : g = ghostsA m0 ps) :
    ((cA s R i ret).envAt k g m).WFRo ∧ Match ((cA s R i ret).envAt k g m) (cA s R i ret).S m ∧
      ((cA s R i ret).envAt k g m).regions[0]? = some (Fragment.fragBase m, s.frame + 8) ∧
      ((cA s R i ret).envAt k g m).regions[1]? = some (ps, 8) ∧
      ((cA s R i ret).envAt k g m).base 0 = Fragment.fragBase m ∧
      (∀ j, (Sym.var j).eval ((cA s R i ret).envAt k g m) = ghostsA m0 ps j) ∧
      ∀ v, (symOf v).eval ((cA s R i ret).envAt k g m) = v.at m0 ps := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hF : s.site.frame = s.frame := rfl
  rw [hF] at n2
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hreg : ((cA s R i ret).envAt k g m).regions =
      [(Fragment.fragBase m, s.frame + 8), (ps, 8), (gotAddr "free", 8)] := by
    rw [hge, show Fragment.fragBase m = Fragment.fragBase m0 by unfold Fragment.fragBase; rw [hh.rsp]]; rfl
  have hv : ∀ j, (Sym.var j).eval ((cA s R i ret).envAt k g m) = ghostsA m0 ps j := by rw [hge]; exact fun _ => rfl
  have h0 : ((cA s R i ret).envAt k g m).regions[0]? = some (Fragment.fragBase m, s.frame + 8) := by rw [hreg]; rfl
  have hr1 : ((cA s R i ret).envAt k g m).regions[1]? = some (ps, 8) := by rw [hreg]; rfl
  have hr2 : ((cA s R i ret).envAt k g m).regions[2]? = some (gotAddr "free", 8) := by rw [hreg]; rfl
  have hb0 : ((cA s R i ret).envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hb1 : ((cA s R i ret).envAt k g m).base 1 = ps := Env.base_eq hr1
  have hb2 : ((cA s R i ret).envAt k g m).base 2 = gotAddr "free" := Env.base_eq hr2
  have hfe : ∀ o, frameAt m0 o = frameAt m o := fun o => by unfold frameAt; rw [hh.rsp]
  have hsym : ∀ v, (symOf v).eval ((cA s R i ret).envAt k g m) = v.at m0 ps := fun v => by
    cases v with
    | ps => exact hv 19
    | own r => exact (hv r.idx).trans (ghostsA_reg m0 ps r)
    | frame o => exact (slot_eval hb0 o).trans (hfe o).symm
    | slot o =>
      refine (hv (40 + o)).trans ?_
      unfold ghostsA
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
      rfl
    | free => exact hv 30
  obtain ⟨-, -, -, -, hgot, hoff⟩ := h1.rtPre
  obtain ⟨gw, gnw, -⟩ := hgot.1 "free" (by simp [runtimeSyms])
  have w4' : ps.toNat + 288 ≤ 2 ^ 64 := w4
  have hnw0 : NoWrap (Fragment.fragBase m) (s.frame + 8) := by unfold NoWrap; rw [hfb]; omega
  have hnw1 : NoWrap ps 8 := by unfold NoWrap; omega
  have hmaps : Mapped m.dmem ps 8 := fun j hj =>
    ProverStateAt.mapped h1.psAt (ps, psSize) List.mem_cons_self j (by simp only [psSize]; omega)
  have hmapg : Mapped m.dmem (gotAddr "free") 8 := gw.1
  refine ⟨ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_, ?_, h0, hr1, hb0, hv, hsym⟩
  · rw [hreg] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hnw0, hnw1, gnw]
  · rw [hreg] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [h1.frame_some hS, hmaps, hmapg]
  · rw [hreg]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_imp_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨?_, got_apart (by omega) hnw0 gnw fun l hl i hi hc => ?_⟩, got_apart (by decide) hnw1 gnw
      fun l hl i hi hc => h1.gotPs l hl i hi (InRange.mono hc (by decide))⟩
    · unfold Apart at a3 ⊢
      rw [n3] at a3
      rw [hfb]
      simp only [hF] at a3
      omega
    · rw [inRange_iff hnw0, hfb] at hc
      by_cases hlt : (gotAddr l + BitVec.ofNat 64 i).toNat < (rspOf m).toNat
      · refine hoff l hl i hi (InRange.mono ((scratch_num n1).mpr ⟨?_, hlt⟩) (Nat.le_add_right _ _))
        omega
      · refine h1.got l hl i hi ?_
        rw [inRange_iff (by rw [hF]; exact n2), hF]
        omega
  · refine Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => ?_) (fun q hq => ?_)
      (fun q hq => by simp [cA] at hq) (fun q hq => by simp [cA] at hq)
    · rcases List.mem_cons.mp hq with rfl | hq
      · show rspOf m = ((cA s R _ ret).envAt k g m).base 0 + BitVec.ofInt 64 8
        rw [hb0]
        exact (BitVec.sub_add_cancel _ _).symm
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
        exact (hh.regs q hq').trans (hsym q.2).symm
    · simp only [cA, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | rfl | rfl | ⟨o, ho, rfl⟩
      · refine Eq.trans ?_ ((slot_byte h1.argPs hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
        exact congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (s.psSlot + 8 + i))) hb0
      · refine (congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (0 + i))) hb1).trans ?_
        dsimp only
        rw [Nat.zero_add, FsAt.tag_zero h1.psAt.1 h1.ground i hi]
        simp [Sym.eval, Sym.byteOf]
      · refine (congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (0 + i))) hb2).trans ?_
        dsimp only
        rw [Nat.zero_add]
        refine Eq.trans ?_ (congrArg (fun a => some (Sym.byteOf a i)) (hv 30).symm)
        have e := Announce.bytes_of_wordAt gw hi
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
        exact e
      · obtain ⟨hle, hag⟩ := hh.slots o ho
        have hi : i < 8 := hi
        have hw0 : ProverAsm.Runtime.WordAt m0.dmem (frameAt m0 o) 8 (frameWord m0 o) := by
          refine ⟨fun t ht => ?_, rfl⟩
          rw [Init.frame_add, ← hag t ht, hfe]
          exact h1.frame (o + t) (by rw [hF]; omega)
        have e := Announce.bytes_of_wordAt hw0 hi
        rw [Init.frame_add, ← hag i hi, hfe] at e
        refine (congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (o + 8 + i))) hb0).trans ?_
        dsimp only
        rw [Init.frag_at m (by omega), show o + 8 + i - 8 = o + i by omega, e]
        exact congrArg (fun a => some (Sym.byteOf a i)) (hsym (.slot o)).symm
    · simp only [cA, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact hb2
    · simp only [cA, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show (Sym.var 19).eval ((cA s R _ ret).envAt k g m) = ((cA s R _ ret).envAt k g m).base 1 + BitVec.ofInt 64 0
      rw [hv 19, hb1]
      exact (BitVec.add_zero _).symm

end

section
variable [Kraken.Labels] {s : ScalarsSite} {rt : Runtime} {S : Nat} {σ : RtState} {sponge sponge' : Sponge}
  {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap} {ps : BitVec 64}
  {m m0 d : MachineData} {R : List (Reg64 × Val)}

omit [Kraken.Labels] in
/-- A walk's ranges: the return slot, or the `ground`'s tag. -/
theorem lim_two {env : Env} (h8 : 8 ≤ (rspOf m).toNat) {n : Nat}
    (h0 : env.regions[0]? = some (Fragment.fragBase m, n)) (h1 : env.regions[1]? = some (ps, 8))
    (hps : ps.toNat + 288 ≤ 2 ^ 64) {a : BitVec 64} (ha : InLim env [(0, 0, 8), (1, 0, 8)] a) :
    InRange (Fragment.fragBase m) 8 a ∨ InRange ps 8 a := by
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have := (rspOf m).isLt
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only at h3 h4
    refine .inl ?_
    rw [inRange_iff (by omega)]
    omega
  · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only at h3 h4
    refine .inr ?_
    rw [inRange_iff (by omega)]
    omega

omit [Kraken.Labels] in
/-- A walk that writes the return slot alone. -/
theorem lim_one {env : Env} (h8 : 8 ≤ (rspOf m).toNat) {n : Nat}
    (h0 : env.regions[0]? = some (Fragment.fragBase m, n)) {a : BitVec 64} (ha : InLim env [(0, 0, 8)] a) :
    InRange (Fragment.fragBase m) 8 a := by
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have := (rspOf m).isLt
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
  obtain rfl := List.mem_singleton.mp hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  simp only at h3 h4
  rw [inRange_iff (by omega)]
  omega

/-! ## What the fragment keeps -/

/-- **A byte of the frame across a run that `PsKept` describes.** -/
theorem frame_kept {t : Site} {pv : VecHdr} {σ' : RtState} (h1 : SiteAt t rt S σ sponge proof openings h ps m)
    (hk : PsKept S ps σ h.proof m σ' pv d) : ∀ q, InRange (rspOf m) t.frame q →
      d.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q ∧ ¬ InRegions (pv.block 1) q := fun q hq => by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hN := hq
  rw [inRange_iff n2] at hN
  have hb : InRange (rspOf m - BitVec.ofNat 64 S) (S + t.frame) q := h1.stk.mpr (by omega)
  refine hk.byte q ?_ (h1.own q ⟨(rspOf m, t.frame), by simp, hq⟩)
    (fun ⟨b, hb1, hb2⟩ => apart_not (a4 b (proof_block hb1)) w1 (w5 b (proof_block hb1)) hb hb2)
    (fun hc => ?_) fun hc => apart_not a3 w1 w4 hb hc
  · obtain ⟨i, hi, e⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [e]
    exact h1.frame i hi
  · have := (scratch_num n1).mp hc
    omega

/-- **The entry facts after writes to the stack, the written slots and the sponge**, data memory kept. -/
theorem siteAt_quiet {t : Site} (h1 : SiteAt t rt S σ sponge proof openings h ps m) (ok : t.Ok)
    (hk : Kept m.dmem d.dmem) (hs : SameOutside m.dmem d.dmem (Wr t S ps m)) (hfs : FsAt d.dmem ps sponge')
    (hg : sponge'.ground = none) (hdf : d.df = false) (hrsp : rspOf d = rspOf m) :
    SiteAt t rt S σ sponge' proof openings h ps d := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  obtain ⟨⟨hS, hr2, hmap⟩, hinv, hla, hso, hgot, hoff⟩ := h1.rtPre
  have hle := ok.psSlot
  refine ⟨hdf, by rw [hrsp]; exact h1.align, ⟨⟨by rw [hrsp]; exact hS, by rw [hrsp]; exact hr2, fun i hi => ?_⟩,
    rt.inv_frame σ _ _ hinv fun q hq => hs q fun hc => (h1.held ok hc).1 hq, LibcWitness.LiveApart.kept hla hk,
    fun q hq => hso q ?_, LibcWitness.GotSlots.frame hgot fun l hl i hi => hs _ fun hc =>
       (h1.held ok hc).2.1 l hl i hi rfl,
    fun l hl i hi hq => hoff l hl i hi ?_⟩, fun i hi => ?_, by rw [hrsp]; exact h1.own, by rw [hrsp]; exact h1.got,
    h1.gotPs, BytesAt.keep h1.rc hs fun i hi hc => ?_, ?_,
    ProverStateAt.keep_fs_rt h1.psAt hfs hs (fun p hp => ⟨(h1.held ok hp).2.2.2, fun ⟨b, hb, hin⟩ =>
      (h1.held ok hp).2.2.1 b hb hin⟩) (blocks_live h1.psAt), hg, by rw [hrsp]; exact h1.apart⟩
  · rw [hrsp]
    exact hk _ (hmap i hi)
  · unfold scratchRet at hq ⊢
    rwa [hrsp] at hq
  · unfold scratchRet at hq ⊢
    rwa [hrsp] at hq
  · rw [hrsp]
    exact hk _ (h1.frame i hi)
  · have hin : InRange Statement.TranscriptTier.rcAddr rcSize (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      inRange_add _ (by rwa [Init.length_rc] at hi)
    rcases hc.num ok with hc | hc
    · exact apart_not a5 w2 w4 hin (InRange.mono hc (by decide))
    · exact apart_not a1 w1 w2 (h1.stk.mpr (by omega)) hin
  · have he : frameAt d t.psSlot = frameAt m t.psSlot := by unfold frameAt; rw [hrsp]
    rw [he]
    refine h1.argPs.of_agree fun i hi => hs _ fun hc => ?_
    rw [Init.frame_add] at hc
    have hN := h1.slotN (o := t.psSlot + i) (by omega)
    rcases hc with hc | hc | ⟨w, hw, hc⟩
    · exact apart_not a3 w1 w4 (h1.stk.mpr (by omega)) (InRange.mono hc (by decide))
    · omega
    · have := ok.off w hw
      omega

end

/-! ## The calls -/

section
variable [Host] {code : List Directive} {k : Nat} {s : ScalarsSite} {rt : Runtime} {S Sa : Nat} {σ0 σ : RtState}
  {sponge0 sponge : Sponge} {proof0 proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap} {ps : BitVec 64}
  {m0 m : MachineData} {R R' : List (Reg64 × Val)}

/-- **A state `d` in the run of calls** that started in `m0` with the runtime at `σ0`: the entry facts with the
runtime at `σ`, the sponge and the proof as they are now and the proof's header `pv`; the round constants still none
of the runtime's; what `PsKept` says since the start; RSP, the registers `R` and the slots (`Held`). -/
structure Ran [Kraken.Labels] (s : ScalarsSite) (rt : Runtime) (S : Nat) (σ0 : RtState) (openings : List (List UInt8))
    (h : PsHeap) (ps : BitVec 64) (m0 : MachineData) (R : List (Reg64 × Val)) (sponge : Sponge) (proof : List UInt8)
    (σ : RtState) (pv : VecHdr) (d : MachineData) : Prop where
  site : SiteAt s.site rt S σ sponge proof openings { h with proof := pv } ps d
  rcOwn : NotOwned σ [(Statement.TranscriptTier.rcAddr, rcSize)]
  kept : PsKept S ps σ0 h.proof m0 σ pv d
  held : Held s R ps m0 d

/-- **The run comes to a call of `add_scalar`** with its precondition, in a state at which the entry facts hold; only the return slot is written. -/
theorem add_call (hp : Placed code k) (hSa : addScalarStack Sa + 8 ≤ S) {m0 : MachineData} {R : List (Reg64 × Val)} {h : PsHeap} (h1 : SiteAt s.site rt S σ sponge proof openings h ps m)
    (hrcO : NotOwned σ [(Statement.TranscriptTier.rcAddr, rcSize)]) (hh : Held s R ps m0 m) {i o j : Nat} {x : E} (hc : addCheck code s R i o j R' = true) (ho : o + 24 ≤ s.frame)
    (hx : BytesAt m.dmem (frameAt m o) x.toBytes) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! addScalarSym ∧ retOf st1.data = Host.addrOf (k + j) ∧ AddScalarPre rt Sa σ sponge proof openings h x st1.data ∧ reg st1.data .rdi = ps ∧
      rspOf st1.data = Fragment.fragBase m ∧ st1.data.df = m.df ∧ Kept m.dmem st1.data.dmem ∧ SameOutside m.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) ∧
      ∀ q ∈ R', calleeSaved q.1 = true ∧ reg st1.data q.1 = q.2.at m0 ps) ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨cs, Sy, hw, l2, l3, l4, l1, l5⟩ := addCheck_run hc
  obtain ⟨hSN, n2, n3⟩ := h1.nums
  have hF : s.site.frame = s.frame := rfl
  obtain ⟨⟨a1, a2, a4, a5⟩, ⟨b1, b3, b4⟩, d1, d2⟩ := h1.geo
  have hrcB : ∀ b ∈ h.blocks, Apart Statement.TranscriptTier.rcAddr rcSize b.1
      b.2 := fun b hb => (List.pairwise_cons.mp (List.pairwise_cons.mp h1.apart.2).2).1 b (List.mem_cons_of_mem _ hb)
  have hpsd := h1.psAt.2.2.2.2.2.2
  obtain ⟨g, hge⟩ : ∃ g, g = ghostsA m0 ps := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, hr0, -, hb0, hv, hsym⟩ := cA_facts h1 (by omega) hh k i j hge
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + i)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  have hs1 : SameOutside m.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) :=
    (hm.sameOutside_within hwf l1).mono fun a ha => lim_one (by omega) hr0 ha
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrdi : reg st1.data .rdi = ps := (hm.regs _ _ l2).trans (hv 19)
  have hrsi : reg st1.data .rsi = frameAt m o := (hm.regs _ _ l3).trans (slot_eval hb0 o)
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l4).trans ?_
    show ((cA s R i j).envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  -- the scalar's slot in the frame
  have hN := h1.slotN (o := o) (by omega)
  have hin : ∀ q, InRange (frameAt m o) 24 q → InRange (rspOf m) s.site.frame q := fun q hq => by
    rw [inRange_iff (by rw [hN]; omega), hN] at hq
    rw [inRange_iff n2]
    omega
  have hXnw : NoWrap (frameAt m o) 24 := by unfold NoWrap; rw [hN]; omega
  have hW : NoWrap (rspOf m - BitVec.ofNat 64 S) S := by unfold NoWrap; rw [n3]; omega
  have hSF : ∀ {r : Region}, Apart (rspOf m - BitVec.ofNat 64 S) (S + s.site.frame) r.1 r.2 →
      Apart (rspOf m - BitVec.ofNat 64 S) S r.1 r.2 ∧ Apart (frameAt m o) 24 r.1 r.2 := fun h => by
    unfold Apart at h ⊢
    rw [n3] at h ⊢
    rw [hN]
    omega
  have hSX : Apart (rspOf m - BitVec.ofNat 64 S) S (frameAt m o) 24 := by unfold Apart; rw [n3, hN]; omega
  have hswap : ∀ {r r' : Region}, Apart r.1 r.2 r'.1 r'.2 → Apart r'.1 r'.2 r.1 r.2 := fun h => by
    unfold Apart at h ⊢; omega
  have hdisj : Statement.TranscriptTier.Disjoint ((rspOf m - BitVec.ofNat 64 S, S) ::
      [(Statement.TranscriptTier.rcAddr, rcSize), (frameAt m o, scalarSize)] ++
        (ps, psSize) :: h.blocks) := by
    simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨⟨hW, a2, hXnw, a4, a5⟩, ⟨(hSF (r := (_, _)) b1).1, hSX, (hSF (r := (_, _)) b3).1, fun b hb => (hSF
        (b4 b hb)).1⟩,
      ⟨hswap (r := (_, _)) (r' := (_, _)) (hSF (r := (_, _)) b1).2, d1, hrcB⟩,
      ⟨(hSF (r := (_, _)) b3).2, fun b hb => (hSF (b4 b hb)).2⟩, d2, (List.pairwise_cons.mp hpsd.2).2⟩
  have hown : NotOwned σ [(ps, psSize), (Statement.TranscriptTier.rcAddr, rcSize), (frameAt m o, scalarSize)] := by
    rintro q ⟨r, hr, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1.own q ⟨(ps, psSize), by simp, hq⟩
    · exact hrcO q ⟨_, List.mem_singleton_self _, hq⟩
    · exact h1.own q ⟨(rspOf m, s.site.frame), by simp, hin q hq⟩
  have hcall := ps_call_pre (n := addScalarStack Sa) h1.rtPre h1.align hSa h1.psAt hdisj hown h1.gotPs
    (hm.df.trans h1.df) hrsp hk1 hs1
  have hslot : ∀ {r : Region}, NoWrap r.1 r.2 → Apart (rspOf m - BitVec.ofNat 64 S) S r.1 r.2 → ∀ q,
      InRange r.1 r.2 q → ¬ InRange (Fragment.fragBase m) 8 q := fun hr ha q hq hc => by
    have := slot_num (by omega) hc
    exact apart_not ha hW hr ((scratch_num hSN).mpr (by omega)) hq
  have hrc1 : RcAt st1.data.dmem := BytesAt.keep h1.rc hs1 fun i hi =>
    hslot a2 (hSF (r := (_, _)) b1).1 _ (inRange_add _ (by rwa [Init.length_rc] at hi))
  have hx1 : BytesAt st1.data.dmem (frameAt m o) x.toBytes := BytesAt.keep hx hs1 fun i hi =>
    hslot (r := (frameAt m o, 24)) hXnw hSX _
      (inRange_add _ (show i < 24 by rwa [NativeProver.Transcript.length_toBytes] at hi))
  exact .done _ ⟨hpc1.1, hpc1.2, ⟨by rw [hrdi, hrsi]; exact hcall, hrc1, h1.ground, by rw [hrsi]; exact hx1⟩, hrdi, hrsp, hm.df, hk1, hs1, fun q hq => ⟨(l5 q hq).1, (hm.regs _ _ (l5 q hq).2).trans (hsym q.2)⟩⟩

/-- **One call of `add_scalar`.** -/
theorem add_one (hp : Placed code k) (hA : AddScalarSpec rt Sa) (hSa : addScalarStack Sa + 8 ≤ S)
    (hpk : s.psSlot + 8 ≤ s.frame) (h0 : SiteAt s.site rt S σ0 sponge0 proof0 openings h ps m0) {pv : VecHdr}
    (hr : Ran s rt S σ0 openings h ps m0 R sponge proof σ pv m) {i o j : Nat} {x : E}
    (hc : addCheck code s R i o j R' = true) (ho : o + 24 ≤ s.frame)
    (hx : BytesAt m0.dmem (frameAt m0 o) x.toBytes) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + j) ∧
      ∃ σ' pv', Ran s rt S σ0 openings h ps m0 R' (observed sponge x) (proof ++ x.toBytes) σ' pv' st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  have h1 := hr.site
  have hrcO := hr.rcOwn
  have hfr0 := frame_kept h0 hr.kept
  have hfe : ∀ o, frameAt m o = frameAt m0 o := fun o => by unfold frameAt; rw [hr.held.rsp]
  have hx : BytesAt m.dmem (frameAt m o) x.toBytes := fun a ha => by
    have ha' : a < 24 := by rwa [NativeProver.Transcript.length_toBytes] at ha
    have hF : s.site.frame = s.frame := rfl
    have hN := h0.slotN (o := o + a) (by omega)
    rw [hfe, (hfr0 _ ?_).1]
    · exact hx a ha
    · rw [Init.frame_add, inRange_iff h0.nums.2.1, hN]
      omega
  obtain ⟨hSN, n2, n3⟩ := h1.nums
  refine (add_call hp hSa h1 hrcO hr.held hc ho hx).bind fun st1 ⟨hpc1, hret1, hpre1, hrdi, hrsp, _, hk1, hs1, hreg1⟩ => ?_
  have hrun := hA σ sponge proof openings { h with proof := pv } x st1.data hpre1
  have hst1 : st1 = ⟨st1.data, Kraken.label! addScalarSym⟩ := by rw [← hpc1]
  rw [← hst1] at hrun
  refine hrun.mono fun st2 h2 => h2.elim (fun ⟨hpc2, hsp2, hq⟩ => .inl ⟨hpc2.trans hret1, ?_⟩) .inr
  unfold AddScalarPost at hq
  rw [hrdi] at hq
  obtain ⟨σ', pv', ht, hps, hno, hdf, hregs⟩ := trStep_of_grown hSN hSa hrsp hk1 hs1 hq
  have hrsp2 : rspOf st2.data = rspOf m := by
    rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  have hgr : (observed sponge x).ground = none := (AddRoot.observed_ground _ _).trans h1.ground
  have hrcM : Mapped m.dmem Statement.TranscriptTier.rcAddr rcSize := by
    have := BytesAt.mapped h1.rc
    rwa [Init.length_rc] at this
  have hrc2 := region_step (F := s.site.frame) (r := (Statement.TranscriptTier.rcAddr, rcSize)) ht
    (show 0 < rcSize by decide) hrcM (fun q hq => hrcO q ⟨_, List.mem_singleton_self _, hq⟩) h1.apart
  have hkn : PsKept S ps σ pv m σ' pv' st2.data :=
    TrStep.kept_all h1.rtPre.2.2.1 (fun b hb => blocks_live h1.psAt b (proof_block hb)) ht
  have hkt := PsKept.trans hr.kept hkn hr.held.rsp
  have hr20 : rspOf st2.data = rspOf m0 := hrsp2.trans hr.held.rsp
  refine ⟨σ', pv', siteAt_step (h := { h with proof := pv }) h1 hrcO hpk ht hps hno hdf hrsp2 hgr,
    fun q ⟨r, hr, hq⟩ => ?_, hkt, hr20, fun q hq => ?_, fun o ho => ⟨(hr.held.slots o ho).1, fun a ha => ?_⟩⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact (hrc2.1 q hq).2
  · obtain ⟨hcs, hq2⟩ := hreg1 q hq
    exact (hregs q.1 hcs).trans hq2
  · have hF0 : s.site.frame = s.frame := rfl
    have hle := (hr.held.slots o ho).1
    have hN := h0.slotN (o := o + a) (by omega)
    refine (frame_kept h0 hkt _ ?_).1
    rw [inRange_iff h0.nums.2.1, hN]
    omega

/-- **The run of calls**, by induction on it. -/
theorem adds_run (hp : Placed code k) (hA : AddScalarSpec rt Sa) (hSa : addScalarStack Sa + 8 ≤ S)
    (hpk : s.psSlot + 8 ≤ s.frame) (h0 : SiteAt s.site rt S σ0 sponge0 proof0 openings h ps m0) :
    ∀ (cs : List (Nat × Nat × List (Reg64 × Val))) (xs : List E) (R : List (Reg64 × Val)) (i : Nat) (σ : RtState)
      (sponge : Sponge) (proof : List UInt8) (pv : VecHdr) (m : MachineData),
    Ran s rt S σ0 openings h ps m0 R sponge proof σ pv m → addsCheck code s R i cs = true →
    (∀ c ∈ cs, c.1 + 24 ≤ s.frame) →
    (cs.map (·.1)).length = xs.length →
    (∀ q ∈ (cs.map (·.1)).zip xs, BytesAt m0.dmem (frameAt m0 q.1) q.2.toBytes) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + lastAt i cs) ∧
      ∃ σ' pv', Ran s rt S σ0 openings h ps m0 (lastRegs R cs) (xs.foldl observed sponge) (proof ++ scalarsBytes xs) σ'
        pv' st.data) ∨ AtStop st) ⟨m, Host.addrOf (k + i)⟩
  | [], [], R, i, σ, sponge, proof, pv, m, hr, _, _, _, _ => by
    refine .done _ (.inl ⟨rfl, σ, pv, ?_⟩)
    show Ran s rt S σ0 openings h ps m0 R sponge (proof ++ []) σ pv m
    rw [List.append_nil]
    exact hr
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hl, _ => by cases hl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hl, _ => by cases hl
  | (o, j, R') :: cs, x :: xs, R, i, σ, sponge, proof, pv, m, hr, hc, hle, hl, hx => by
    simp only [addsCheck, Bool.and_eq_true] at hc
    refine Eventually.bind (add_one hp hA hSa hpk h0 hr hc.1 (hle _ List.mem_cons_self)
      (hx (o, x) List.mem_cons_self))
      fun st r => r.elim (fun ⟨hpc, σ1, pv1, hr1⟩ => ?_) fun hs => .done _ (.inr hs)
    obtain ⟨d, pc⟩ := st
    simp only at hpc hr1
    subst hpc
    have e : proof ++ scalarsBytes (x :: xs) = proof ++ x.toBytes ++ scalarsBytes xs := by
      rw [List.append_assoc]
      rfl
    rw [e]
    exact adds_run hp hA hSa hpk h0 cs xs R' j σ1 (observed sponge x) (proof ++ x.toBytes) pv1 d hr1 hc.2
      (fun c hc => hle c (List.mem_cons_of_mem _ hc)) (Nat.succ.inj hl) fun q hq => hx q (List.mem_cons_of_mem _ hq)

/-- **The challenge**: the call of `duplex`. -/
theorem draw_one {jt : List (Nat × Nat)} (hp : Placed code k) (hD : DuplexSpec) (hS : duplexStack + 8 ≤ S)
    (ok : s.site.Ok) (h1 : SiteAt s.site rt S σ sponge proof openings h ps m) (hh : Held s R ps m0 m)
    {i j : Nat} (hc : drawCheck code jt s R i j = true) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧
      SiteAt s.site rt S σ (sampled sponge).2 proof openings h ps st.data ∧
      BytesAt st.data.dmem (frameAt m s.out) (sampled sponge).1.toBytes ∧
      SameOutside m.dmem st.data.dmem (Wr s.site S ps m) ∧ rspOf st.data = rspOf m ∧
      ∀ q ∈ s.final, reg st.data q.1 = q.2.at m0 ps) ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨cs, Sy, hw, l2, l3, l4, l1, l5, l6⟩ := drawCheck_run hc
  obtain ⟨hSN, n2, n3⟩ := h1.nums
  have hF : s.site.frame = s.frame := rfl
  have hDS : duplexStack = 296 := rfl
  obtain ⟨⟨a1, a2, a4, a5⟩, ⟨b1, b3, b4⟩, d1, d2⟩ := h1.geo
  have hout : s.out + 24 ≤ s.site.frame := ok.writes (s.out, 24) (List.mem_singleton_self _)
  have a4' : ps.toNat + 288 ≤ 2 ^ 64 := a4
  obtain ⟨g, hge⟩ : ∃ g, g = ghostsA m0 ps := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, h0, hr1, hb0, hv, hsym⟩ := cA_facts h1 (by omega) hh k i j hge
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + i)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  have hs1 : SameOutside m.dmem st1.data.dmem (fun a => InRange (Fragment.fragBase m) 8 a ∨ InRange ps 8 a) :=
    (hm.sameOutside_within hwf l1).mono fun a ha => lim_two (by omega) h0 hr1 a4' ha
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrdi : reg st1.data .rdi = frameAt m s.out := (hm.regs _ _ l2).trans (slot_eval hb0 s.out)
  have hrsi : reg st1.data .rsi = ps := (hm.regs _ _ l3).trans (hv 19)
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l4).trans ?_
    show ((cA s R i j).envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hN := h1.slotN (o := s.out) (by omega)
  have hsubN : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m).toNat - 304 := by
    rw [hrsp, hDS, Fragment.sub_toNat (by omega), hfb]
    omega
  have hW1 : ∀ q, InRange (Fragment.fragBase m) 8 q ∨ InRange ps 8 q → Wr s.site S ps m q := fun q hq => by
    rcases hq with hq | hq
    · have := slot_num (by omega) hq
      exact .inr (.inl (by omega))
    · exact .inl (InRange.mono hq (by decide))
  -- the sponge, its tag written `0`
  have hfs1 : FsAt st1.data.dmem ps sponge := by
    refine FsAt.retag h1.psAt.1 h1.ground (fun t ht => ?_) fun t h8 ht => hs1 _ fun hc => ?_
    · have hbw := hm.bytesAt_write hr1 (o := 0) (n := 8) (by decide) (v := .lit 0) fun t ht => by
        rw [Nat.zero_add]; exact l5 t ht
      have e := hbw t (by simp only [List.length_map, List.length_range]; exact ht)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_map, List.getElem_range] at e
      rw [e]
      simp [Sym.eval, Sym.byteOf]
    · have hpi : (ps + BitVec.ofNat 64 t).toNat = ps.toNat + t := toNat_add_ofNat _ _ (by omega)
      rcases hc with hc | hc
      · have h2 := slot_num (by omega) hc
        exact apart_not (p := ps + BitVec.ofNat 64 t) b3 a1 a4 (h1.stk.mpr (by omega))
          (inRange_add ps (show t < 288 by omega))
      · rw [inRange_iff (by omega), hpi] at hc
        omega
  have hrc1 : RcAt st1.data.dmem := BytesAt.keep h1.rc hs1 fun i hi hc => by
    have hin : InRange Statement.TranscriptTier.rcAddr rcSize (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      inRange_add _ (by rwa [Init.length_rc] at hi)
    rcases hc with hc | hc
    · have h2 := slot_num (by omega) hc
      exact apart_not b1 a1 a2 (h1.stk.mpr (by omega)) hin
    · exact apart_not d1 a2 a4 hin (InRange.mono hc (by decide))
  have hstk : StackOk st1.data duplexStack := by
    refine ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun t ht => hk1 _ ?_⟩
    have h2 : (rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 304 + t := by
      rw [toNat_add_ofNat _ _ (by rw [hsubN]; omega), hsubN]
    have h3 : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8)
        (rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 t) :=
      InRange.mono ((scratch_num hSN).mpr (by omega)) (Nat.le_add_right _ _)
    obtain ⟨a, ha, e⟩ := ProverAsm.Commit.X64.InRange.exists h3
    rw [e]
    exact h1.rtPre.1.2.2 a ha
  have hpre : DuplexPre sponge st1.data := by
    refine ⟨hm.df.trans h1.df, hstk, hrc1, by rw [hrsi]; exact hfs1, ?_, ?_⟩
    · rw [hrdi]
      intro t ht
      have ht : t < 24 := ht
      rw [Init.frame_add]
      exact hk1 _ (h1.frame (s.out + t) (by omega))
    · rw [hrdi, hrsi, disjoint4_iff]
      unfold NoWrap at a2
      unfold Apart at b1 b3 d1
      rw [n3] at b1 b3
      simp only [stackRegion, Apart, NoWrap, hsubN, hN, stateSize, scalarSize, hDS] at b1 b3 d1 ⊢
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine call_leaf hpc1 (hD sponge) hpre fun st2 hpc2 hsp2 ⟨hbytes, hfs2, hso2, hsv2, hdf2⟩ => .done _ ?_
  rw [hrdi] at hbytes hso2
  rw [hrsi] at hfs2 hso2
  have hrsp2 : rspOf st2.data = rspOf m := by
    rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  have hs2 : SameOutside m.dmem st2.data.dmem (Wr s.site S ps m) := (hs1.trans hso2).mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact hW1 q hq
    · exact .inl hq
    · refine .inr (.inr ⟨(s.out, 24), List.mem_singleton_self _, ?_⟩)
      have hq : InRange (frameAt m s.out) 24 q := hq
      rw [inRange_iff (by rw [hN]; omega), hN] at hq
      exact hq
    · unfold scratch at hq
      rw [inRange_iff (by rw [hsubN]; omega), hsubN] at hq
      exact .inr (.inl (by omega))
  have hgr : (duplexed sponge).ground = none := by
    have e := sampled_ground sponge
    rwa [sampled_none h1.ground] at e
  rw [sampled_none h1.ground]
  refine ⟨hpc2, siteAt_quiet h1 ok (hk1.trans hsv2.2) hs2 hfs2 hgr hdf2 hrsp2, hbytes, hs2, hrsp2, fun q hq => ?_⟩
  obtain ⟨hr1, hr2⟩ := l6 q hq
  exact ((hsv2.1 q.1 hr1).trans (hm.regs _ _ hr2)).trans (hsym q.2)

/-- **A run of `add_scalar` calls and the challenge after it** meets `ScalarsPre` to `ScalarsPost`, or stops in the
allocator. The calls are `cs`, each with its scalar's offset and its return; `duplex` returns at `j`. The premises: the
code's checks, the contracts of `add_scalar` and `duplex`, enough stack, and `ScalarsPre`. -/
theorem scalars_spec {jt : List (Nat × Nat)} {cs : List (Nat × Nat × List (Reg64 × Val))} {xs : List E} {i j : Nat}
    (hp : Placed code k) (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S)
    (hS : duplexStack + 8 ≤ S) (ok : s.site.Ok) (hsl : ∀ o ∈ s.slots, o + 8 ≤ s.frame)
    (hle : ∀ c ∈ cs, c.1 + 24 ≤ s.frame) (hcs : addsCheck code s s.start i cs = true)
    (hcj : drawCheck code jt s (lastRegs s.start cs) (lastAt i cs) j = true)
    (hm0 : ScalarsPre s rt S σ sponge proof openings h (cs.map (·.1)) xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + j) ∧
      ∃ σ' pv, ScalarsPost s rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  have h1 := hm0.toSiteAt
  have hr0 : Ran s rt S σ openings h ps m s.start sponge proof σ h.proof m :=
    ⟨h1, hm0.rcOwn, ⟨fun q _ h2 h3 _ _ => ⟨rfl, h2, h3⟩, fun b hb hn => ⟨hb, hn⟩, ⟨rfl, rfl⟩⟩,
      rfl, hm0.regs, fun o ho => ⟨hsl o ho, fun _ _ => rfl⟩⟩
  refine Eventually.bind (adds_run hp hA hSa ok.psSlot h1 cs xs s.start i σ sponge proof h.proof m hr0 hcs hle
    hm0.scalars.1 hm0.scalars.2) fun st r => r.elim (fun ⟨hpc, σ', pv, hr⟩ => ?_) fun hs => .done _ (.inr hs)
  obtain ⟨d, pc⟩ := st
  simp only at hpc hr
  subst hpc
  have g4 := hr.held.rsp
  refine Eventually.mono (draw_one hp hD hS ok hr.site hr.held hcj)
    fun st ⟨hpc, e1, e2, e3, e4, e5⟩ => .inl ⟨hpc, σ', pv, e1, hr.rcOwn, ?_, fun q q1 q2 q3 q4 q5 q6 => ?_,
      hr.kept.live, hr.kept.threads, e4.trans g4, e5⟩
  · have he : frameAt d s.out = frameAt m s.out := by unfold frameAt; rw [g4]
    rwa [he] at e2
  · obtain ⟨k1, k2⟩ := hr.kept.byte q q1 q2 q3 q4 q5
    refine ⟨(e3 q fun hc => ?_).trans k1, k2⟩
    obtain ⟨n1, n2, n3⟩ := h1.nums
    have hout : s.out + 24 ≤ s.site.frame := ok.writes (s.out, 24) (List.mem_singleton_self _)
    have hN := h1.slotN (o := s.out) (by omega)
    rcases hc with hc | hc | ⟨w, hw, hc⟩
    · exact q5 (InRange.mono hc (by decide))
    · rw [g4] at hc
      exact q4 ((scratch_num n1).mpr hc)
    · obtain rfl := List.mem_singleton.mp hw
      rw [g4] at hc
      refine q6 ?_
      rw [inRange_iff (by rw [hN]; omega), hN]
      exact hc

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite
