module

public import ProverAsm.Bus.X64.Products.RL.B.Loop
public import ProverAsm.Bus.X64.Products.RL.B.Alloc

/-!
# `RL`'s scalar message (part b): walks with the loops' facts

Part b's facts with the `coarsen`s' loops' (`XL`: `XB` and `LI`). `b_winWalk`: a walk with no call
(`winOk`), each leaf by `b_win`, the target's loops' facts given (`hLI`). `b_plainWalkL`:
`b_plainWalk` with the loops' facts, each leaf's given from the ghosts it gives (`leafσ`; a call's,
off its results).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open R BIN

@[expose] public section

/-- Part b's facts and the loops' at tree `t`'s cut at directive `i`. -/
def XL (t T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  XB t T sc bk i σ g d ∧ LI t i g

theorem Plain.winCut {c : Cut2} (h : Plain c) (hb : ∀ r ∈ c.born, r = 8 ∨ r = 9) : WinCut c :=
  ⟨h.std, ⟨[], by rw [h.rs, List.append_nil]⟩, .inl (by rw [h.length]), fun r hr => (hb r hr).elim .inl (.inr ∘ .inl),
    ⟨[], by rw [h.al, List.append_nil]⟩, h.bounds_drop, h.dirty⟩

section
variable [Host] {k t : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At tree `t`'s cut `B` with `PR`, part b's facts and the loops'. -/
abbrev BAtL (t k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (B : Cut2) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
      (XL t T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d) g st

/-- `PR` with the loops' facts dropped. -/
theorem _root_.ProverAsm.Bus.X64.Products.RL.PR.xlB {i : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a (XL t T sc (Blk σ0 m0 T pool wp cell sc a) i) g d) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a (XB t T sc (Blk σ0 m0 T pool wp cell sc a) i) g d :=
  let ⟨_, hrt, hl, hp, hx⟩ := h.rt
  h.at h.base (fun _ _ => rfl) hrt hl hp hx.1

/-- The loops' facts of `PR`'s. -/
theorem _root_.ProverAsm.Bus.X64.Products.RL.PR.xlL {i : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a (XL t T sc (Blk σ0 m0 T pool wp cell sc a) i) g d) : LI t i g :=
  let ⟨_, _, _, _, hx⟩ := h.rt; hx.2

/-- `PR` with the loops' facts added. -/
theorem _root_.ProverAsm.Bus.X64.Products.RL.PR.withL {i : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a (XB t T sc (Blk σ0 m0 T pool wp cell sc a) i) g d)
    (hI : LI t i g) : PR rt σ0 m0 T pool wp cell dtpoff sc a (XL t T sc (Blk σ0 m0 T pool wp cell sc a) i) g d :=
  let ⟨_, hrt, hl, hp, hx⟩ := h.rt
  h.at h.base (fun _ _ => rfl) hrt hl hp ⟨hx, hI⟩

/-- **A walk with no call into or out of windows** (`winOk`): from `A` with `PR` and `XL`, a leaf at a
cut `B` of `tgts t` at one of `outs` with theirs (`b_win`; `A`'s window from `hwA`, `B`'s loops' facts
from `hLI`, given `B`'s aliases, and its window from `hwB`), or a stop. -/
theorem b_winWalk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XL t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hrun : run code jumpTargets (stops t) A.i A.S = some lv)
    (hw : walkOk t A (tgts t) (some lv) = true) {outs : List Nat} {R : Nat → (Nat → BitVec 64) → Prop} (hwin : winOk A (tgts t) outs (some lv) = true)
    (hwA : ∀ σr (d : MachineData), (∀ b ∈ σr.live, NoWrap b.1 b.2) → LI t A.i g →
      XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i σr g d → WinIn (Blk σ0 m0 T pool wp cell sc a) σr g A)
    (hLI : ∀ l ∈ lv, ∀ n B, l.stop = .at n → (tgts t).find? (·.i == n) = some B →
      CondsOk (A.envAt k g st.data) l.conds → LI t A.i g →
      ∀ σr, LiveMapped σr st.data.dmem → XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i σr g st.data →
      (∀ d, ∀ q ∈ B.aliases.drop 2,
        q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) d) =
          (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2) →
      LI (tB t B.i) B.i (gOf (σOf [] A B l.S) (A.envAt k g st.data)) ∧ R n (gOf (σOf [] A B l.S) (A.envAt k g st.data)))
    (hwB : ∀ l ∈ lv, ∀ n B, l.stop = .at n → (tgts t).find? (·.i == n) = some B → n ∈ outs →
      ∀ σr (d : MachineData), (∀ b ∈ σr.live, NoWrap b.1 b.2) →
      LI (tB t B.i) B.i (gOf (σOf [] A B l.S) (A.envAt k g st.data)) →
      XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i σr (gOf (σOf [] A B l.S) (A.envAt k g st.data)) d →
      WinIn (Blk σ0 m0 T pool wp cell sc a) σr (gOf (σOf [] A B l.S) (A.envAt k g st.data)) B) :
    Eventually (step1 Host.exe) (fun s => (∃ n ∈ outs, ∃ B, (tgts t).find? (·.i == n) = some B ∧ ∃ g',
      At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
        (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
          (XL (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d) g' s ∧ R n g') ∨ AtStop s) st := by
  have hAw := winOk_src hwin
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
    (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) fun h => ⟨h.1, h.2.xlB⟩
  have hLA : LI t A.i g := hA.p.2.xlL
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA'.p.2.rt
  refine b_walk hp hpre hS hAw.std hA' hrun hw (fun _ h => .inr h)
    (fun l hl n B hs hB st' hm hc hpc => ?_) (fun l hl lb n B hs _ _ _ _ _ => (winOk_call hwin hl hs).elim)
  obtain ⟨hn, hBw', hal1, -⟩ := winOk_leaf hwin hl hs hB
  obtain ⟨hLB, hR⟩ := hLI l hl n B hs hB hc hLA σ1 hrt1.2.1.1.2.2 hx1 fun d => alOk_alias hal1
  have h := b_win hpre hS hAw.std hAw.rs' hAw.born hAw.dirty hBw'.std hBw'.rs' hBw'.rs hBw'.al hBw'.bounds hA' hw
    hwin hl hs hB hm hc hpc (fun σr d hnw hx => hwA σr d hnw hLA hx)
    (fun σr d hnw hx _ => hwB l hl n B hs hB hn σr d hnw hLB hx)
  exact .done _ (.inl ⟨n, hn, B, hB, _, h.mapP fun h => ⟨h.1, h.2.withL hLB⟩, hR⟩)

/-- **`b_plainWalk` with the loops' facts**: each leaf's target's given from the ghosts it gives
(`hLI`, any ghosts the call's results aside agreeing with them). -/
theorem b_plainWalkL (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XL t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hrun : run code jumpTargets (stops t) A.i A.S = some lv)
    (hw : walkOk t A (tgts t) (some lv) = true) {outs : List Nat}
    (hpl : plainOk t A (tgts t) outs (some lv) = true) {R : Nat → (Nat → BitVec 64) → Prop}
    (hLI : ∀ l ∈ lv, ∀ B σ ex, leafσ t A (tgts t) l = some (B, σ, ex) → CondsOk (A.envAt k g st.data) l.conds →
      LI t A.i g → (∀ σr, LiveMapped σr st.data.dmem → XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i σr g st.data →
      ∀ g' : Nat → BitVec 64, (∀ j, ex.contains j = false → g' j = gOf σ (A.envAt k g st.data) j) →
      LI (tB t B.i) B.i g' ∧ R B.i g')) :
    Eventually (step1 Host.exe) (fun s => (∃ n ∈ outs, ∃ B, (tgts t).find? (·.i == n) = some B ∧ ∃ g',
      At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
        (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
          (XL (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d) g' s ∧ R n g') ∨ AtStop s) st := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
    (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) fun h => ⟨h.1, h.2.xlB⟩
  have hLA : LI t A.i g := hA.p.2.xlL
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA'.p.2.rt
  obtain ⟨hAp, hAb, hpl⟩ := plainOk_parts hpl
  refine b_walk hp hpre hS hAp.std hA' hrun hw (fun _ h => .inr h)
    (fun l hl n B hs hB st' hm hc hpc => ?_) (fun l hl lb n B hs hB st1 hm hc hpc => ?_)
  · have h := hpl l hl
    simp only [plainLeaf, hs, hB, Bool.and_eq_true] at h
    obtain ⟨hst, ⟨⟨hn, hBp⟩, h26⟩, hprg⟩ := h
    have hBp := isPlain_plain hBp
    obtain ⟨hLB, hR⟩ := hLI l hl B _ [] (leafσ_at hs hB) hc hLA σ1 hrt1.2.1.1.2.2 hx1 _ fun _ _ => rfl
    have hi : B.i = n := by have h := List.find?_some hB; simpa using h
    rw [hi] at hR
    refine .done _ (.inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, (b_stack hpre hS hAp.std hBp.std hA' hw hl
      hs hB hm hpc (fun q hq => List.all_eq_true.mp hst q hq) (fun j hj => prgFree_lookup hprg hj)
      (fun q hq hh => ?_) (fresh2_none (by rw [hBp.length]; exact of_decide_eq_true h26)) (hBp.alias _ _)
      (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil)
      fun σr _ hx hpf => xb_edge hw hl hs hB hc (CellsKept.of_pool hpf) hx).mapP
        fun h => ⟨h.1, h.2.withL hLB⟩, hR⟩)
    rw [hAp.dirty] at hq
    simp only [List.tail_cons, List.mem_singleton] at hq
    subst hq
    exact absurd hh (by decide)
  · have h := hpl l hl
    simp only [plainLeaf, hs, hB, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hst, ⟨⟨⟨⟨⟨hn, hBp⟩, hcl⟩, h26⟩, hrsp⟩, hprg⟩, hex⟩ := h
    have hkeep : ∀ j, PRG j → (σB t n A B l.S).lookup j = none := fun j hj => prgFree_lookup hprg hj
    have hex' : ∀ j, PRG j → (exOf (callee t n).res (callee t n).resM).contains j = false := fun j hj => by
      rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]; exact prgFree_not hex hj
    have hlim := fun q hq => List.all_eq_true.mp hst q hq
    have hi : B.i = n := by have h := List.find?_some hB; simpa using h
    have hLB : ∀ d2 : MachineData, LI (tB t B.i) B.i
        (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) d2) ∧
        R n (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) d2) :=
      fun d2 => (hLI l hl B _ _ (leafσ_call hs hB) hc hLA σ1 hrt1.2.1.1.2.2 hx1 _ fun _ he => gC_gOf he).imp_right
        fun h => by rwa [hi] at h
    have add : ∀ {s : MachineState}, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
        (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
          (XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
        (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) s.data) s →
        (∃ n ∈ outs, ∃ B, (tgts t).find? (·.i == n) = some B ∧ ∃ g',
          At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
            (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
              (XL (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d) g' s ∧ R n g') ∨ AtStop s :=
      fun h => .inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, h.mapP fun h => ⟨h.1, h.2.withL (hLB _).1⟩, (hLB _).2⟩
    rcases hcl with ((⟨⟨hlb, hn0⟩, hcl⟩ | ⟨hlb, hok⟩) | ⟨hlb, hok⟩) | ⟨hlb, hok⟩
    · exact (b_free hpre hS hSr hfree hAp hAb (isPlain_plain hBp) hA' hw hl hs hB hlb hn0
        (List.isEmpty_iff.mp hcl) hm hc hpc (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono fun _ h => add h
    · exact (b_rustAlloc hpre hS hSr hal hAp hAb (isPlain_plain hBp) hA' hw hl hs hB hlb hok hm hc hpc
        (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono fun _ h => add h
    · exact (b_malloc hpre hS hSr hmal hAp hAb (isPlain_plain hBp) hA' hw hl hs hB hlb hok hm hc hpc
        (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono fun _ h => add h
    · exact (b_rustRealloc hpre hS hSr hral hAp hAb (isPlain_plain hBp) hA' hw hl hs hB hlb hok hm hc hpc
        (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono fun _ h => add h

end

end

end ProverAsm.Bus.X64.Products.RL.B
