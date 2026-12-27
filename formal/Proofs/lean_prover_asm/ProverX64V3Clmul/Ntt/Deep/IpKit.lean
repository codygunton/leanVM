module

public import ProverX64V3Clmul.Ntt.Deep.IpBase
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: the kit for its walks

- `wenv`: the environment of a walk, from its regions. `wenv_wf1`: one region is written, and it is apart from the
  others. `wenv_wf2`: the frame and the cell are written.
- `go`: a walk of the closure's code within `Rd` and `Wr`.
- `regs_get`, `slots_leaf`: a leaf's registers, and its writes in region `0`.
- `Cx`: a claim in a state of the dispatch. Its lemmas are the facts on the claim's stack and cell that the walks ask.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk)
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The environment of a walk at `d`: its regions, the read-only ones, the variables, the return address. -/
def wenv (d : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Env :=
  { Env.ofMachine d rs vars ret with roRegions := ro }

/-- **A claim in a state of the dispatch**, in the memory `d`. -/
structure Cx [Host] {Loc : Type} (D : Disp) (x : IpArgs) (k ka kf kr N0 : Nat) (P : SinkParts Loc)
    (Bad : BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (d : DataMem) : Prop where
  at_ : IpAt D x k ka kf kr N0 P Bad
  co : ClaimOf D.T D.job.tasks c
  pre : IpPre D x c m0
  glob : IpGlob D x P d γ
  ghost : GhostOk D.rt D.T γ d

end

public section

/-! ## Environments -/

section
variable {d : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}

theorem allOf_of {α : Type} {p : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, p a) → AllOf p l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- **One region is written**, the first one, and it is apart from the others. -/
theorem wenv_wf1 {b : BitVec 64} {n : Nat} (hm : ∀ p ∈ (b, n) :: rs, Mapped d.dmem p.1 p.2 ∧ NoWrap p.1 p.2)
    (hro : ∀ r, 0 < r → r ≤ rs.length → r ∈ ro) (hap : ∀ p ∈ rs, Apart b n p.1 p.2) :
    (wenv d ((b, n) :: rs) ro vars ret).WFRo := by
  refine Env.wf_of_ro (env := wenv d ((b, n) :: rs) ro vars ret) (allOf_of hm) fun r r' a a' m m' hr hne h1 h2 => ?_
  have h1 : ((b, n) :: rs)[r]? = some (a, m) := h1
  have h2 : ((b, n) :: rs)[r']? = some (a', m') := h2
  have hr1 := (List.getElem?_eq_some_iff.mp h1).1
  rw [List.length_cons] at hr1
  obtain rfl : r = 0 := Classical.byContradiction fun h => hr (hro r (by omega) (by omega))
  obtain ⟨j, rfl⟩ : ∃ j, r' = j + 1 := ⟨r' - 1, by omega⟩
  rw [List.getElem?_cons_zero] at h1
  rw [List.getElem?_cons_succ] at h2
  cases h1
  exact hap _ (List.mem_of_getElem? h2)

/-- **The frame and the cell are written.** -/
theorem wenv_wf2 {a b : BitVec 64} {n m : Nat} (ha : Mapped d.dmem a n ∧ NoWrap a n)
    (hb : Mapped d.dmem b m ∧ NoWrap b m) (hap : Apart a n b m) : (wenv d [(a, n), (b, m)] ro vars ret).WFRo := by
  refine Env.wf_of_ro (env := wenv d [(a, n), (b, m)] ro vars ret) ⟨ha, hb, trivial⟩
    fun r r' x x' l l' _ hne h1 h2 => ?_
  have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  rcases (show (r = 0 ∧ r' = 1) ∨ (r = 1 ∧ r' = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases h1
    cases h2
    exact hap
  · cases h1
    cases h2
    unfold Apart at hap ⊢
    omega

/-- **A walk of the closure's code**, within bytes `Rd` and `Wr` that hold its regions. Its environment is that of the
machine `d`, which can be one before the walk's start. -/
theorem go [Host] {k : Nat} (hk : NativeRustcX64.Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat}
    {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) {st : MachineState}
    (hwf : (wenv d rs ro vars ret).WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk (wenv d rs ro vars ret) k) lv) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ p ∈ rs, ∀ q, InRange p.1 p.2 q → Rd q)
    (hWr : ∀ (r : Nat) (p : BitVec 64 × Nat), rs[r]? = some p → r ∉ ro → ∀ q, InRange p.1 p.2 q → Wr q)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (wenv d rs ro vars ret) S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (wenv d rs ro vars ret) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') lv) : Eventually (step1Acc Rd Wr Host.exe) R st :=
  walk_thenAcc hk hw hwf hret
    (fun r b n hb _ hj => hRd (b, n) (List.mem_of_getElem? (show rs[r]? = some (b, n) from hb)) _
      (ProverAsm.Runtime.inRange_ofLt hj))
    (fun r b n hb hr _ hj => hWr r (b, n) hb hr _ (ProverAsm.Runtime.inRange_ofLt hj)) hpc hm cont

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem ofInt_zero (a : BitVec 64) : a = a + BitVec.ofInt 64 0 := (ProverX64V3Clmul.Trace.add_ofInt_zero a).symm

end

/-! ## Leaves -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- A register of a leaf. -/
theorem regs_get (hm : Match env S m) {rs : List (Reg64 × Sym)} (h : regsOk rs S = true) {r : Reg64} {v : Sym}
    (hin : (r, v) ∈ rs) : reg m r = v.eval env :=
  hm.regs r v (of_decide_eq_true (List.all_eq_true.mp h _ hin))

omit [Kraken.Labels] in
theorem regsOk_tail {p : Reg64 × Sym} {rs : List (Reg64 × Sym)} (h : regsOk (p :: rs) S = true) :
    regsOk rs S = true := (Bool.and_eq_true_iff.mp (show (_ && regsOk rs S) = true from h)).2

/-- **The writes of a leaf in region `0`**: the slots `ws`, and at most a return address at `r`. -/
theorem slots_leaf (hm : Match env S m) (hwf : env.WFRo) {B : BitVec 64} {n r : Nat}
    (hb : env.regions[0]? = some (B, n)) {ws : List (Nat × Sym)} (h : slotsOk n r ws S = true) :
    Kept env.mem0 m.dmem ∧ SameOutside env.mem0 m.dmem (InRange B n) ∧
      (∀ w ∈ ws, w.1 + 8 ≤ n → WordAt m.dmem (B + BitVec.ofNat 64 w.1) 8 (w.2.eval env).toNat) ∧
      ∀ o < n, ¬ (r ≤ o ∧ o < r + 8) → (∀ w ∈ ws, ¬ (w.1 ≤ o ∧ o < w.1 + 8)) →
        m.dmem.get? (B + BitVec.ofNat 64 o) = env.mem0.get? (B + BitVec.ofNat 64 o) := by
  simp only [slotsOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨hm.kept_ro hwf, fun q hq => ?_, fun w hw ho => ?_, fun o ho hr hws => ?_⟩
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf h2 fun r hr b sz hb' hin => hq ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb] at hb'
    cases hb'
    exact hin
  · exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb ho (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp h1 w hw)))
  · have e := hm.mem 0 B n hb o ho
    unfold memByte at e
    rwa [ProverX64V3Clmul.Runtime.keepsOff_none h3 ho (by
      intro ab hab
      rcases List.mem_cons.mp hab with rfl | hab
      · exact hr
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hab
        exact hws w hw)] at e

/-- A leaf with no write. -/
theorem same_leaf (hm : Match env S m) (hwf : env.WFRo) (h : S.mem = []) (q : BitVec 64) :
    m.dmem.get? q = env.mem0.get? q :=
  ProverX64V3Clmul.Trace.get?_of_unwritten (rs := []) hm hwf (by simp [ProverX64V3Clmul.Trace.writesIn, h])
    fun _ hr => absurd hr List.not_mem_nil

/-- A word that a walk loads, as an address. -/
theorem load_addr {r o : Nat} {v : BitVec 64} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v.toNat) :
    env.load r o 8 = v :=
  (ProverX64V3Clmul.Trace.eval_load h).trans (ProverX64V3Clmul.Trace.ofNat_toNat' v)

end

/-! ## A claim in a state -/

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d : DataMem} {q : BitVec 64}

namespace Cx

variable (C : Cx D x k ka kf kr N0 P Bad c m0 γ d)
include C

theorem room : 288 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomRt

theorem loc (hq : scratchRet m0 D.S q) : D.Local q := LocalJob.scratch_local C.pre.stk C.co hq

theorem solid : Solid D γ d := C.glob.solid

theorem foot : FootOk D (fun _ _ => False) c γ := C.at_.foot C.glob C.co

/-- Each byte of the footprint. -/
theorem facts (hq : jWr D True (fun _ _ => False) c m0 γ q) :
    ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
  foot_facts C.at_.entryOk C.foot C.co C.pre.stk C.ghost C.solid hq

theorem stk_map (hq : scratchRet m0 D.S q) : (d.get? q).isSome := (C.facts (jWr_stk hq)).2.1

theorem cell_map : Mapped d (cellOf D c) scratchCellBytes := fun _ hj =>
  (C.facts (jWr_cell (ProverAsm.Runtime.inRange_ofLt hj))).2.1

theorem cell_nw : NoWrap (cellOf D c) scratchCellBytes := (C.at_.entryOk.tls _ C.co.2.2).1.2.2.2.2.2.2.2.2.2

theorem cell_stk (hq : InRange (cellOf D c) scratchCellBytes q) : ¬ scratchRet m0 D.S q := fun h =>
  C.at_.entryOk.cell_loc C.co.2.2 hq (C.loc h)

theorem tok_stk (hq : InWords (γ.tok c.worker) q) : ¬ scratchRet m0 D.S q := fun h =>
  C.at_.entryOk.loc_src (C.loc h) (C.glob.pool.tok _ C.co.2.2 q hq)

theorem tok_cell (hq : InWords (γ.tok c.worker) q) : ¬ InRange (cellOf D c) scratchCellBytes q := fun h =>
  C.at_.entryOk.cell_src C.co.2.2 h (C.glob.pool.tok _ C.co.2.2 q hq)

/-- The frame as a region. -/
theorem frame_reg : Mapped d (fr m0 0) 168 ∧ NoWrap (fr m0 0) 168 :=
  have hN : 160 ≤ D.S := Nat.le_trans (by decide) C.room
  ⟨fun _ hj => C.stk_map (fr_in C.pre.stack hN (ProverAsm.Runtime.inRange_ofLt hj)), fr_nw C.pre.stack hN⟩

theorem frame_stk (hq : InRange (fr m0 0) 168 q) : scratchRet m0 D.S q :=
  fr_in C.pre.stack (Nat.le_trans (by decide) C.room) hq

theorem fr_stk {o : Nat} (ho : o < 168) : scratchRet m0 D.S (fr m0 o) :=
  Deep.fr_stk C.pre.stack (Nat.le_trans (by decide) C.room) ho

/-- A region off the stack is apart from the frame. -/
theorem frame_apart {b : BitVec 64} {n : Nat} (hn : 0 < n) (h : ∀ q, InRange b n q → ¬ scratchRet m0 D.S q) :
    Apart (fr m0 0) 168 b n :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun _ hj hin =>
    h _ (ProverAsm.Runtime.inRange_ofLt hj) (C.frame_stk hin)

/-- A region that the claims share: data memory, off the claim's stack. -/
theorem region {p : BitVec 64 × Nat} (hp : p ∈ x.rs) : (Mapped d p.1 p.2 ∧ NoWrap p.1 p.2) ∧
    ∀ q, InRange p.1 p.2 q → ¬ scratchRet m0 D.S q := by
  have hR : ∀ q, InRange p.1 p.2 q → x.R q := fun q hq => .inl ⟨p, hp, hq⟩
  refine ⟨⟨fun j hj => ?_, C.at_.nw p hp⟩, fun q hq h => (C.at_.use (hR q hq)).1 (C.loc h)⟩
  have h := C.at_.use (hR _ (ProverAsm.Runtime.inRange_ofLt hj))
  exact (C.solid _ h.2.1 h.2.2.1).1

/-- **The end of a segment with no call of the runtime**: the code wrote only the claim's footprint. -/
theorem here {st st' : MachineState} {e : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hd : st.data.dmem = d)
    (hk : Kept d st'.data.dmem) (hs : SameOutside d st'.data.dmem (jWr D True (fun _ _ => False) c m0 γ))
    (hB : B c m0 (e + 1) (γ.tok c.worker) st') :
    Post0 D B c m0 e γ st (fun _ => False) st' := by
  subst hd
  have E := C.at_.entryOk
  have hhole : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone := fun p _ hn => by
    rw [hs p fun h => not_isSome hn (C.facts h).2.1]
    exact hn
  have hG' : GhostOk D.rt D.T γ st'.data.dmem :=
    LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts h).2.2.1 hq) hk
      fun l hl j hj => hs _ fun h => (C.facts h).2.2.2 l hl j hj (BarFix.self _)
  refine ⟨γ, [], hB, hG', ⟨fun q _ hq => hk q hq, fun _ _ => rfl, fun _ hb => .inl hb, fun _ hq => .inl hq,
    fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩, fun _ h => h.elim,
    fun h => absurd trivial h, fun h => h.elim, fun _ hq => .inl hq, fun b hb h => .inr (h.resolve_left fun h => h hb),
    fun _ h => absurd h List.not_mem_nil, hhole, fun q hq => hs q fun h => hq (.inl ⟨h, (C.facts h).1⟩), ?_⟩
  rw [ite_eq_right (Nat.succ_ne_zero e)]

/-- **The claim after writes of its own**, with the same ghost state. -/
theorem move {d' : DataMem} (hk : Kept d d') (hs : SameOutside d d' (jWr D True (fun _ _ => False) c m0 γ)) :
    Cx D x k ka kf kr N0 P Bad c m0 γ d' := by
  have hhole : ∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone := fun p _ hn => by
    rw [hs p fun h => not_isSome hn (C.facts h).2.1]
    exact hn
  have hG' : GhostOk D.rt D.T γ d' :=
    LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts h).2.2.1 hq) hk
      fun l hl j hj => hs _ fun h => (C.facts h).2.2.2 l hl j hj (BarFix.self _)
  refine ⟨C.at_, C.co, C.pre, (C.glob.step C.at_ C.ghost C.co C.pre.stk hG' ⟨fun q _ hq => hk q hq, fun _ _ => rfl,
    fun _ hb => .inl hb, fun _ hq => .inl hq, fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq,
    rfl, rfl⟩ (fun _ hq => .inl hq) (fun b hb h => h.resolve_left fun h => h hb) hhole
    fun q hq => hs q fun h => hq (.inl ⟨h, (C.facts h).1⟩)).1, hG'⟩

/-- A word of the job, now. -/
theorem word {a : BitVec 64} {r o v : Nat} (hr : (a, r) ∈ x.rs) (hu : UsizeAt D.mem (off a o) v) (ho : o + 8 ≤ r) :
    WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  ProverAsm.Bus.X64.wordAt_of_usizeAt (C.glob.usize hu hr ho)

theorem word0 {a : BitVec 64} {r v : Nat} (hr : (a, r) ∈ x.rs) (hu : UsizeAt D.mem a v) (ho : 8 ≤ r) :
    WordAt d (a + BitVec.ofNat 64 0) 8 v :=
  C.word (o := 0) hr (by rw [off, BitVec.add_zero]; exact hu) ho

end Cx

end

end

#guard_axioms slots_leaf
#guard_axioms Cx.here

end ProverX64V3Clmul.Ntt.Deep
