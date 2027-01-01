module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCtx
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Body
public import ProverAsm.Commit.X64.RunLayers.Learn
import ProverAsm.Heavy

/-!
# Cuts inside the body of `prove_layer` (x86-64)

A walk between two places of the body goes from a template (`Cut2`) to a template, as in a whole function. But the body's places need not say what a function's cuts say of the entry: the run's invariant (`LRun`) has
it. So a place is a cut (`TAt`) of a function that starts with no data memory (`blank`): then `At2`'s clauses about the entry hold of every state.

- Region `0` of each template is the frame, `74480` bytes from ghost `17`, `16` below RSP: region offset `o + 16` is the code's `o(%rsp)`.
- `TAt.leaf`: the run across a leaf, which writes the frame and bytes of the call's own (`Ours`).
- `RegsAt`: the other regions are data memory off the frame, apart from each other where one is written.
- `TAt.edge`: a leaf at the next template, whose regions are given anew by `RegsAt`.
- `TAt.back`: the return of a callee that kept the regions (`LSt`).
- `TAt.mk'`: a place from the state's facts.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- A start with no data memory: RSP at the frame's end, RBP as in the body. -/
def blank (c : LCall) : MachineData := { regs := (c.m0.regs.set64 .rsp (c.l + 74472#64)).set64 .rbp (rspOf c.m0 - 8#64) }

/-- **At the template `A`** in the body of the call `c`. -/
abbrev TAt [Host] (k : Nat) (c : LCall) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k (blank c) 74472 (fun _ ↦ False) noH A P g st

/-- A byte of the call's own outside the frame: the result's, the scratch's, or one of the blocks `bl`. -/
def Own (c : LCall) (bl : List Region) (q : BitVec 64) : Prop := (InRange c.out 456 q ∨ InRegions (scratchBlocks c.tb c.pdb) q) ∨ ∃ b ∈ bl, InRange b.1 b.2 q

/-- **The regions past the frame**: data memory off the frame, apart where one of the two is written. -/
structure RegsAt [Kraken.Labels] (c : LCall) (d : MachineData) (B : Cut2) (g : Nat → BitVec 64) : Prop where
  reg : ∀ r b n, 1 ≤ r → (B.regions g)[r]? = some (b, n) → Reg1 c.dc d (b, n)
  apart : ∀ r r' b b' n n', 1 ≤ r → 1 ≤ r' → r ≠ r' → r ∉ B.ro → (B.regions g)[r]? = some (b, n) → (B.regions g)[r']? = some (b', n') → Apart b n b' n'

/-- The frame is region `0`. -/
def fr0 (A : Cut2) : Bool := decide (A.rs[0]? = some (17, 74480)) && !A.born.contains 0 && !A.ro.contains 0

/-- A bound that says that an offset of the frame is a multiple of `16` or `32`. -/
def bdOk (q : Sym × Nat) : Bool := match q with
  | (.bin .and .W64 (.ptr 0 (.ofNat o)) (.lit 15), 1) => decide (o % 16 = 0)
  | (.bin .and .W64 (.ptr 0 (.ofNat o)) (.lit 31), 1) => decide (o % 32 = 16)
  | _ => false

/-- The ranges of the frame lie in it. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q ↦ q.1 != 0 || decide (q.2.2 ≤ 74480)

/-- `A` has the bound `q`, and `σ` keeps it. -/
def keepBd (σ : List (Nat × Sym)) (A B : Cut2) (q : Sym × Nat) : Bool := decide (q ∈ A.bounds) && decide (tsub σ [] A.toCut B.toCut q.1 = some q.1)

/-- The check of an edge with `p` common regions: the leaf's writes in `lim`, the aliases of `B` that `A` does not have are `new`, its bounds `nb`. -/
def edgeT (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) (new : List (Sym × Nat × Int)) (nb : List (Sym × Nat)) : Bool :=
  fr0 A && fr0 B && edgeOkF 18 σ A B p S lim && B.bounds.all (fun q ↦ bdOk q || keepBd σ A B q || decide (q ∈ nb)) && B.aliases.all fun q ↦ keepA σ A B q || decide (q ∈ new)

/-- The check of an edge inside the code of a product: no new region. -/
def stepE (A B : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  (mkσ B S).all (fun q ↦ decide (200 ≤ q.1)) && edgeT (mkσ B S) A B B.rs.length S lim [] []

/-- `stepE`, and the next table of terms. -/
def stageT (D : Nat → List Term) (nm : List (Nat × List Nat)) (gs : List Nat) (A B : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) (eA eB : Tab) : Bool :=
  stepE A B S lim && decide (stepTab D nm (mkσ B S) gs eA = some eB)

/-- The writes `lim` are in the frame, or in the region of `n` bytes from the ghost `rv` on. -/
def limW (rv n : Nat) (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (decide (q.1 = 0) && decide (q.2.2 ≤ 74480)) || (decide (A.rs[q.1]? = some (rv, n)) && decide (q.2.2 ≤ n))

/-- What the run's invariant names besides the call: the dispatch's lines, the blocks, the transcript, the runtime. -/
structure Rx where
  lines : Nat → BitVec 64 × Nat
  bl : List Region
  sp : Sponge
  pf : List UInt8
  pv : VecHdr
  σ : RtState

/-- The run's invariant. -/
abbrev Rx.Run [Kraken.Labels] (x : Rx) (c : LCall) (d : MachineData) : Prop := LRun c x.lines x.bl x.sp x.pf x.pv x.σ d

/-- **At a cut of a stretch of code** that started with the memory `d0` and the ghosts `g0`, its ghosts from `200` on with the terms `e`; the code writes the frame and the `n` bytes from the ghost `rv` on. -/
structure PT [Kraken.Labels] (c : LCall) (x : Rx) (el : Nat → ProverAsm.FieldE.F192) (rv n : Nat) (d0 : DataMem) (g0 : Nat → BitVec 64) (e : Tab) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  run : x.Run c d
  df : d.df = false
  low : ∀ j < 200, g j = g0 j
  tab : ∀ j l, look e j = some l → g j = den (limbN el) l
  ch : SameOutside d0 d.dmem fun a ↦ InRange c.l 74480 a ∨ InRange (g0 rv) n a

/-- The check of a callee's return: the results `res`, the frame's ranges `dr` that it may write, and those, `dx`, of the other regions. -/
def backT (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) (dr : List (Nat × Nat)) (dx : List (Nat × Nat × Nat) := []) : Bool :=
  fr0 A && fr0 B && callOk2 σ res [] A B B.rs.length S lim ((dr.map fun ab ↦ (0, ab.1, ab.2)) ++ dx) [] && B.bounds.all bdOk && B.aliases.isEmpty

end

public section

theorem blank_none (c : LCall) (a : BitVec 64) : (blank c).dmem.get? a = none := by
  show (∅ : DataMem).get? a = none
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem blank_unm (c : LCall) (a : BitVec 64) : Unm (blank c) a := by
  unfold Unm
  rw [blank_none]
  rfl

theorem blank_kept (c : LCall) (d : DataMem) : Kept (blank c).dmem d := fun a ha ↦ by rw [blank_none] at ha; cases ha

theorem blank_rsp (c : LCall) : rspOf (blank c) = c.l + 74472#64 := by
  show ((c.m0.regs.set64 .rsp _).set64 .rbp _).get64 .rsp = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_self]

variable [Host] {k : Nat} {c : LCall} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState} {S : SState}
  {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ2 : RtState}

omit [Host] in
theorem fr0_spec (h : fr0 A = true) : A.rs[0]? = some (17, 74480) ∧ 0 ∉ A.born ∧ 0 ∉ A.ro := by
  simp only [fr0, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

omit [Host] in
/-- Ghost `17` is the frame's base. -/
theorem fixed_l (h : Fixed (blank c) 74472 g) : g 17 = c.l := by
  have := h.base
  rw [blank_rsp] at this
  exact (BitVec.add_left_inj _).mp this

omit [Host] in
/-- Ghost `5` is RBP's value in the body. -/
theorem fixed_rbp (h : Fixed (blank c) 74472 g) : g Reg64.rbp.idx = rspOf c.m0 - 8#64 := (h.regs .rbp).trans (get64_set64_self (c.m0.regs.set64 .rsp (c.l + 74472#64)) .rbp _)

omit [Host] in
theorem reg0 (hf : Fixed (blank c) 74472 g) (h0 : fr0 A = true) : (A.regions g)[0]? = some (c.l, 74480) := by
  rw [Cut.regions_get, (fr0_spec h0).1]
  exact congrArg (fun x ↦ some (x, 74480)) (fixed_l hf)

/-- **The run across a leaf** whose writes lie in the frame and in the call's own bytes. -/
theorem TAt.leaf (he : LEntry c) (hA : TAt k c A P g st) (h : LRun c lines bl sp' pf' pv σc st.data) (hm : Match (A.envAt k g st.data) S st'.data) (h0 : fr0 A = true)
    {lim : List (Nat × Nat × Nat)} (hl : limOk lim = true) (hw : writesWithin S lim = true) (ho : ∀ q, InLim (A.envAt k g st.data) (lim.filter (·.1 != 0)) q → Own c bl q) :
    LRun c lines bl sp' pf' pv σc st'.data ∧ SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) ∧ Kept st.data.dmem st'.data.dmem ∧ st'.data.df = st.data.df := by
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  refine ⟨h.write he hk hs fun q hq ↦ ?_, hs, hk, hm.df⟩
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
  by_cases hp0 : p.1 = 0
  · have hb' : (A.regions g)[p.1]? = some (b, sz) := hb
    rw [hp0, reg0 hA.fixed h0] at hb'
    cases hb'
    have hlim := List.all_eq_true.mp hl p hp
    simp only [hp0, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hlim
    refine .inl (he.stk_scratch ?_)
    have := he.frameOk.1.lo
    rw [he.stk_iff]
    have e1 : c.dc.lo.toNat = c.lo.toNat := rfl
    have e2 : c.dc.base.toNat = c.l.toNat := rfl
    omega
  · exact .inr (ho q ⟨p, List.mem_filter.mpr ⟨hp, by simpa using hp0⟩, b, sz, hb, h1, h2⟩)

omit [Host] in
/-- The frame's bounds hold. -/
theorem bdOk_spec [Kraken.Labels] (he : LEntry c) {q : Sym × Nat} (h : bdOk q = true) {env : Env} (hb : env.base 0 = c.l) : (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2, -, -⟩ := he.l_ok
  have key : ∀ (o m : Nat), m = 15 ∨ m = 31 → (c.l.toNat + o) % (m + 1) = 0 →
      ((Sym.bin .and .W64 (.ptr 0 (.ofNat o)) (.lit m)).eval env).toNat < 1 := fun o m hm ho ↦ by
    show ((env.base 0 + BitVec.ofInt 64 (o : Int)) &&& BitVec.ofNat 64 m).toNat < 1
    rw [hb, BitVec.ofInt_natCast, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hm with rfl | rfl
    · rw [show 15 % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · rw [show 31 % 2 ^ 64 = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  unfold bdOk at h
  split at h
  · rename_i o
    exact key o 15 (.inl rfl) (by have := of_decide_eq_true h; omega)
  · rename_i o
    exact key o 31 (.inr rfl) (by have := of_decide_eq_true h; omega)
  · cases h

theorem base0 (hf : Fixed (blank c) 74472 g) (h0 : fr0 A = true) (d : MachineData) : (A.envAt k g d).base 0 = c.l :=
  Env.base_eq (env := A.envAt k g d) (reg0 hf h0)

/-- The regions are new ones of a cut that keeps the frame. -/
theorem RegsAt.fresh (he : LEntry c) {d : MachineData} (hr : RegsAt c d B g) (hf : Fixed (blank c) 74472 g) (h0 : fr0 B = true) : Fresh2 (blank c) d (fun _ ↦ False) B g 1 := by
  intro r hr1 b n hb
  obtain ⟨hpos, hM, hN, hoff⟩ := hr.reg r b n hr1 hb
  have hfN : NoWrap c.l 74480 := he.frameOk.1.frame_nw
  refine ⟨hM, hN, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ _ _ h ↦ h, fun _ _ _ ↦ .inr (blank_none c _)⟩
  by_cases h2 : r2 = 0
  · subst h2
    rw [reg0 hf h0] at hb2
    cases hb2
    have : Apart c.l 74480 b n := apart_of_off hN hfN hpos (by decide) hoff
    unfold Apart at this ⊢
    omega
  · rcases hro with hro | hro
    · exact hr.apart r r2 b b2 n n2 hr1 (by omega) (Ne.symm hne) hro hb hb2
    · have := hr.apart r2 r b2 b n2 n (by omega) hr1 hne hro hb2 hb
      unfold Apart at this ⊢
      omega

/-- **A leaf at the next template**, whose regions are `RegsAt`. -/
theorem TAt.edge (he : LEntry c) (hA : TAt k c A P g st) (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {p : Nat} {new : List (Sym × Nat × Int)} {nb : List (Sym × Nat)} (hok : edgeT σ A B p S lim new nb = true)
    (hr : Fresh2 (blank c) st'.data (fun _ ↦ False) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ new, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ nb, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) : TAt k c B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ ↦ rfl
  unfold edgeT at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hA0, hB0⟩, h1⟩, h3⟩, h4⟩ := hok
  have hfx : Fixed (blank c) 74472 (gOf σ (A.envAt k g st.data)) := hA.fixed.of_low fun j hj ↦ by
    have h1' := h1
    unfold edgeOkF at h1'
    simp only [Bool.and_eq_true, List.all_eq_true] at h1'
    have hs : σ.all (fun q ↦ decide (18 ≤ q.1)) = true := List.all_eq_true.mpr fun q hq ↦ decide_eq_true (Nat.le_of_ble_eq_true (h1'.1.1.1.1.1.1.1.1.2 q hq))
    simp only [gOf, fixed_sv hs hj]
    rfl
  have ev : ∀ {e : Sym}, tsub σ [] A.toCut B.toCut e = some e → e.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = e.eval (A.envAt k g st.data) := fun h ↦ tsub_eval hv h
  refine hA.nextFO hm hpc h1 hr (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun a _ ↦ .inr (.inr (.inr (blank_unm c a)))) hP
  rotate_left
  · rcases Bool.or_eq_true_iff.mp (h3 q hq) with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact bdOk_spec he h (base0 hfx hB0 _)
      · unfold keepBd at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [ev h.2]
        exact hA.m.bounds _ _ h.1
    · exact hbd q (of_decide_eq_true h)
  rcases Bool.or_eq_true_iff.mp (h4 q hq) with h | h
  · unfold keepA at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ev h.1.2, base_keep h.2]
    exact hA.m.aliases _ _ _ h.1.1
  · exact hal q (of_decide_eq_true h)

/-- No data memory at the start: nothing to keep. -/
theorem toNone (hA : At2 k (blank c) 74472 (fun _ ↦ False) noH A P g st (some fun _ ↦ True)) : TAt k c A P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, blank_kept c _, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **The return of a callee** that kept the regions past the frame, and the frame but its ranges `dr`. -/
theorem TAt.back (he : LEntry c) (hA : TAt k c A P g st) {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} (hL : LSt c.dc 16 X dr st1.data σ2 st2.data)
    {dx : List (Nat × Nat × Nat)} (hX : ∀ r b n, 1 ≤ r → (A.regions g)[r]? = some (b, n) → ∀ i < n, X (b + BitVec.ofNat 64 i) ∨ (r, 0, n) ∈ dx ∧ (st2.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (hpc : st2.pc = Host.addrOf (k + B.i)) (hsp : rspOf st2.data = rspOf st1.data + 8#64)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)} (hok : backT σ res A B S lim dr dx = true)
    (hP : P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) : TAt k c B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2 := by
  unfold backT at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hA0, hB0⟩, h1⟩, h3⟩, h4⟩ := hok
  have hr0 := reg0 hA.fixed hA0
  have hfx : Fixed (blank c) 74472 (gC σ res [] (A.envAt k g st.data) st2.data) := hA.fixed.of_low fun j hj ↦ by
    have h1' := h1
    simp only [callOk2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hx⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h1'
    have hn : (exOf res []).contains j = false := by
      cases hc : (exOf res []).contains j with
      | false => rfl
      | true => have := hx j (by simpa using hc); omega
    rw [gC_gok σ res [] _ st2.data j hn, fixed_sv (List.all_eq_true.mpr fun q hq ↦ decide_eq_true (hs q hq)) hj]
    rfl
  refine toNone ((At2.toRel (rel := some fun _ ↦ True) hA).call_result (H' := noH) (Qc := fun _ d ↦ d = st2.data) (Rc := fun a ↦ ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n, a ≠ b + BitVec.ofNat 64 i) hm rfl h1 hpc hsp rfl
    fun st3 h3' ↦ ?_)
  rw [h3']
  refine ⟨⟨fun a ha ↦ ?_, fun _ _ ↦ .inr (blank_unm c _), fun r b n hb i hi h ↦ h r b n hb i hi rfl, fun a ha hs ↦ ?_, hsv⟩, fun _ h ↦ absurd h List.not_mem_nil,
    fresh2_none (Nat.le_refl _), fun q hq ↦ ?_, fun q hq ↦ bdOk_spec he (List.all_eq_true.mp h3 q hq) (base0 hfx hB0 _), fun a _ ↦ .inr (.inr (.inr (blank_unm c a))), hP⟩
  · have h2 : ∃ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) ∧ ∃ i < n, a = b + BitVec.ofNat 64 i := by
      by_contra hc
      exact ha (.inr (.inl fun r b n hb i hi e ↦ hc ⟨r, b, n, hb, i, hi, e⟩))
    obtain ⟨r, b, n, hb, i, hi, rfl⟩ := h2
    by_cases hr : r = 0
    · subst hr
      rw [hr0] at hb
      cases hb
      refine hL.frame i hi fun ab hab hin ↦ ha (.inl ⟨(0, ab.1, ab.2), List.mem_append_left _ (List.mem_map_of_mem (f := fun ab : Nat × Nat ↦ (0, ab.1, ab.2)) hab), c.l, 74480, hr0, ?_⟩)
      have := he.frameOk.1.base_add (o := i) hi
      have e : c.dc.base = c.l := rfl
      rw [e] at this
      rw [this]
      exact ⟨Nat.add_le_add_left hin.1 _, Nat.add_lt_add_left hin.2 _⟩
    · refine (hX r b n (by omega) hb i hi).elim (fun h ↦ (hL.keep _ h).1) fun h ↦ absurd (.inl ⟨_, List.mem_append_right _ h.1, b, n, hb, ?_⟩) ha
      have hn : b.toNat + n ≤ 2 ^ 64 := hA.wf.noWrap r b n hb
      have : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
      exact ⟨Nat.add_le_add_left (Nat.zero_le _) _, Nat.add_lt_add_left hi _⟩
  · have h2 : ∃ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) ∧ ∃ i < n, a = b + BitVec.ofNat 64 i := by
      by_contra hc
      exact ha ⟨fun r b n hb i hi e ↦ hc ⟨r, b, n, hb, i, hi, e⟩, .inl trivial⟩
    obtain ⟨r, b, n, hb, i, hi, rfl⟩ := h2
    by_cases hr : r = 0
    · subst hr
      rw [hr0] at hb
      cases hb
      exact (hL.stk _ (he.frameOk.1.frame_stack hi)).1
    · exact (hX r b n (by omega) hb i hi).elim (fun h ↦ (hL.keep _ h).2.1) (·.2)
  · rw [List.isEmpty_iff.mp h4] at hq
    cases hq

omit [Host] in
/-- The start's ghosts: the fixed ones, `f` from `18` on. -/
theorem fixed_start (f : Nat → BitVec 64) : Fixed (blank c) 74472 (fun j ↦ if j < 18 then fixedG (blank c) 74472 j else f j) :=
  (show Fixed (blank c) 74472 (fixedG (blank c) 74472) from ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩).of_low fun _ hj ↦ ite_eq_left hj

/-- **A place from the state's facts.** -/
theorem TAt.mk' (he : LEntry c) (hf : Fixed (blank c) 74472 g) (h0 : fr0 A = true) (hborn : A.born = []) (hb : A.bounds.all bdOk = true) (hpc : st.pc = Host.addrOf (k + A.i))
    (hstk : ∀ q, skipK.Stk c.dc q → (st.data.dmem.get? q).isSome) (hr : RegsAt c st.data A g)
    (hreg : ∀ p ∈ A.regs, st.data.regs.get64 p.1 = p.2.eval (A.envAt k g st.data))
    (hk : ∀ w ∈ A.words, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i))
    (hlb : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hP : P g st.data) : TAt k c A P g st := by
  have hfr := hr.fresh he hf h0
  have hr0 := reg0 hf h0
  refine ⟨hpc, hf, ⟨fun r b n hb ↦ ?_, fun r b n hb i hi ↦ ?_, fun r r' b b' n n' hro hne hb hb' ↦ ?_⟩,
    Cut2.match_of hreg hk hlb hal hv fun q hq ↦ bdOk_spec he (List.all_eq_true.mp hb q hq) (base0 hf h0 _), blank_kept c _,
    fun q hq ↦ absurd (.inr (.inr (.inr (blank_unm c q)))) hq, fun _ _ _ _ _ _ _ h ↦ h, fun r hr' ↦ ?_, hP⟩
  · rcases Nat.eq_zero_or_pos r with rfl | h
    · rw [show (A.envAt k g st.data).regions[0]? = _ from hr0] at hb
      cases hb
      exact he.frameOk.1.frame_nw
    · exact (hfr r h b n hb).2.1
  · rcases Nat.eq_zero_or_pos r with rfl | h
    · rw [show (A.envAt k g st.data).regions[0]? = _ from hr0] at hb
      cases hb
      exact hstk _ (he.frameOk.1.frame_stack hi)
    · exact (hfr r h b n hb).1 i hi
  · rcases Nat.eq_zero_or_pos r with rfl | h
    · have := (hfr r' (by omega) b' n' hb').2.2.1 0 b n (Ne.symm (Ne.symm hne)) hb (.inr (fr0_spec h0).2.2)
      unfold Apart at this
      omega
    · exact (hfr r h b n hb).2.2.1 r' b' n' (Ne.symm hne) hb' (.inl hro)
  · rw [hborn] at hr'
    cases hr'

/-- **More words of a place**, by their bytes. -/
theorem TAt.know (hA : TAt k c A P g st) {ws : List Write}
    (hk : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    TAt k c { A with words := ws ++ A.words } P g st :=
  have hm := hA.m
  ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩,
    { hm with known := fun w hw ↦ (List.mem_append.mp hw).elim (hk w) (hm.known w) }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- A ghost that the edge does not name. -/
theorem gOf_ne {σ : List (Nat × Sym)} {j : Nat} {d : MachineData} (h : ∀ p ∈ σ, j ≠ p.1) : gOf σ (A.envAt k g d) j = g j := by
  have : σ.lookup j = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    simpa using h p hp
  unfold gOf sv
  rw [this]
  rfl

/-- Other facts at a place. -/
theorem TAt.facts (hA : TAt k c A P g st) (h : P' g st.data) : TAt k c A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h⟩

omit [Host] in
theorem stageT_of {D : Nat → List Term} {nm : List (Nat × List Nat)} {gs : List Nat} {lim : List (Nat × Nat × Nat)} {eA eB : Tab} (h : stepE A B S lim = true)
    (ht : stepTab D nm (mkσ B S) gs eA = some eB) : stageT D nm gs A B S lim eA eB = true := Bool.and_eq_true_iff.mpr ⟨h, decide_eq_true ht⟩

/-- **From one cut of a product's code to the next.** -/
theorem TAt.stage {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {D : Nat → List Term} {el : Nat → ProverAsm.FieldE.F192} {x : Rx} {rv n : Nat} {d0 : DataMem} {g0 : Nat → BitVec 64}
    (hp : Placed code k) (he : LEntry c) (hD : ∀ i, den (limbN el) (D i) = limbN el i) (hown : ∀ a, InRange (g0 rv) n a → Own c x.bl a) (hrv : rv < 200)
    {nm : List (Nat × List Nat)} {gs : List Nat} {lim : List (Nat × Nat × Nat)} {eA eB : Tab} (hw : run code jt cuts A.i A.S = some [⟨[], S, .at B.i⟩])
    (hs : stageT D nm gs A B S lim eA eB = true) (hl : limW rv n A lim = true) (hA : TAt k c A (PT c x el rv n d0 g0 eA) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', TAt k c B (PT c x el rv n d0 g0 eB) g' st') st := by
  have hP := hA.p
  refine hA.walk hp hw ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  unfold stageT stepE at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  have h2' := h2
  unfold edgeT edgeOkF at h2'
  simp only [Bool.and_eq_true] at h2'
  have h0 : fr0 A = true := h2'.1.1.1.1
  have hwr : writesWithin S lim = true := h2'.1.1.2.1.1.2
  have hlim := List.all_eq_true.mp hl
  have hin : ∀ a, InLim (A.envAt k g st.data) lim a → InRange c.l 74480 a ∨ InRange (g0 rv) n a := fun a ⟨q, hq, b, sz, hb, a1, a2⟩ ↦ by
    have hb : (A.regions g)[q.1]? = some (b, sz) := hb
    have := hlim q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨e, hle⟩ | ⟨e, hle⟩
    · rw [e, reg0 hA.fixed h0] at hb
      cases hb
      refine .inl ?_
      unfold InRange
      bv_omega
    · rw [Cut.regions_get, e] at hb
      cases hb
      refine .inr ?_
      rw [← hP.low rv hrv]
      unfold InRange
      bv_omega
  have hlo : limOk lim = true := List.all_eq_true.mpr fun q hq ↦ by
    have := hlim q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨-, hle⟩ | ⟨e, hle⟩
    · simp [hle]
    · by_cases hq0 : q.1 = 0
      · rw [hq0, (fr0_spec h0).1] at e
        cases e
        simp [hle]
      · simp [hq0]
  obtain ⟨hR, hS, -, hdf⟩ := hA.leaf he hP.run hm h0 hlo hwr fun a ⟨q, hq, b, sz, hb, a1, a2⟩ ↦ by
    have hb : (A.regions g)[q.1]? = some (b, sz) := hb
    obtain ⟨hq, hq0⟩ := List.mem_filter.mp hq
    have := hlim q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨e, -⟩ | ⟨e, hle⟩
    · simp [e] at hq0
    · rw [Cut.regions_get, e] at hb
      cases hb
      refine hown a ?_
      rw [← hP.low rv hrv]
      unfold InRange
      bv_omega
  have hlow : ∀ j < 200, gOf (mkσ B S) (A.envAt k g st.data) j = g j := fun j hj ↦ by
    have : sv (mkσ B S) j = .var j := by
      unfold sv
      have : (mkσ B S).lookup j = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        have := h1 p hp
        have hne : j ≠ p.1 := by omega
        simpa using hne
      rw [this]; rfl
    unfold gOf
    rw [this]; rfl
  refine .done _ ⟨_, hA.edge he hm hpc h2 (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    ⟨hR, hdf.trans hP.df, fun j hj ↦ (hlow j hj).trans (hP.low j hj), fun j l hj ↦ ?_, (hP.ch.trans hS).mono fun a ha ↦ ha.elim id (hin a)⟩⟩
  by_cases hc : 100 ≤ j ∧ j < 172
  · refine (hlow j (by omega)).trans (hP.tab j l ?_)
    unfold look at hj ⊢
    rw [ite_eq_left hc] at hj ⊢
    exact hj
  · unfold look at hj
    rw [ite_eq_right hc] at hj
    exact stepTab_sound (env := A.envAt k g st.data) hD hP.tab h3 j l hj

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.leaf
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.edge
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.back
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.mk'
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.stage
