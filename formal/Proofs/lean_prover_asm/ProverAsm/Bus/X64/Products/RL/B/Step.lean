module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import ProverAsm.Bus.X64.Products.Stops

/-!
# `RL`'s scalar message (part b): from cut to cut

A leaf of a `walkOk` walk at no cut is at a panic (`panics`, calls of stop entries or the heads of
their blocks, all `Products.panicSites`), RSP the local area's base (`walkOk_stop`); the run reaches
a stop (`leaf_panic`). A leaf at a cut is `e_step`'s (`b_edge`), a call's `e_call`'s (`b_call`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

@[expose] public section

theorem panics_sites : ∀ d ∈ panics, d ∈ panicSites := by decide

/-- A stack range is on no heap region. -/
theorem stackLim_not_heap {q : Nat × Nat × Nat} (h : StackLim q = true) : q.1 ∉ heap := by
  simp only [StackLim, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [heap, own, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- A leaf of a `walkOk` walk stops at a cut or a call. -/
theorem walkOk_stops {t : Nat} {A : Cut2} {Bs : List Cut2} {lv : List Leaf}
    (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) :
    (∃ n, l.stop = .at n) ∨ ∃ lb n B, l.stop = .call lb n ∧ Bs.find? (·.i == n) = some B := by
  have h' := List.all_eq_true.mp (walkOk_parts hw).1 l hl
  unfold Products.leafOk at h'
  cases hs : l.stop with
  | «at» n => exact .inl ⟨n, rfl⟩
  | call lb n =>
    rw [hs] at h'
    dsimp only at h'
    cases hB : Bs.find? (·.i == n) with
    | none => rw [hB] at h'; cases h'
    | some B => exact .inr ⟨lb, n, B, rfl, hB⟩
  | _ => rw [hs] at h'; cases h'

section
variable [Host] {k t : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf at a panic**: the leaf of a `walkOk` walk from a standard cut at no cut reaches a
stop. -/
theorem leaf_panic (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = none)
    (hm : Match (A.envAt k g st.data) l.S st'.data) (hpc : st'.pc = Host.addrOf (k + n)) :
    Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨hd, hrsp⟩ := walkOk_stop hw hl hs hB
  exact panic_leaf hp hpre hS hAs hA hm hrsp (panics_sites n hd) hpc

/-- **A walk of tree `t` from `A`**: its panics reach a stop (`R` holds there, `hR`); a leaf at a cut
`B` of `tgts t` goes on by `hcut`, a call leaf returning to one by `hcall` (each given the leaf's
branch, `CondsOk`). -/
theorem b_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAs : Std A) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {lv : List Leaf} (hrun : run code jumpTargets (stops t) A.i A.S = some lv)
    (hw : walkOk t A (tgts t) (some lv) = true) {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (hcut : ∀ l ∈ lv, ∀ n B, l.stop = .at n → (tgts t).find? (·.i == n) = some B →
      ∀ st', Match (A.envAt k g st.data) l.S st'.data → CondsOk (A.envAt k g st.data) l.conds →
        st'.pc = Host.addrOf (k + B.i) → Eventually (step1 Host.exe) R st')
    (hcall : ∀ l ∈ lv, ∀ lb n B, l.stop = .call lb n → (tgts t).find? (·.i == n) = some B →
      ∀ st1, Match (A.envAt k g st.data) l.S st1.data → CondsOk (A.envAt k g st.data) l.conds →
        Stop.Ok (A.envAt k g st.data) k st1 (.call lb n) → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk hp hA hrun (allOf_of_forall fun l hl => ?_)
    (allOf_of_forall fun l hl st' ⟨hm, hc, hpc⟩ => ?_)
  · rcases walkOk_stops hw hl with ⟨n, hs⟩ | ⟨lb, n, -, hs, -⟩
    · rw [hs]; trivial
    · rw [hs, walkOk_ret hw hl hs]; rfl
  · rcases walkOk_stops hw hl with ⟨n, hs⟩ | ⟨lb, n, B, hs, hB⟩
    · rw [hs] at hpc
      cases hB : (tgts t).find? (·.i == n) with
      | none => exact Eventually.mono (leaf_panic hp hpre hS hAs hA hw hl hs hB hm hpc) hR
      | some B =>
        have hi : B.i = n := by have h := List.find?_some hB; simpa using h
        exact hcut l hl n B hs hB st' hm hc (by rw [hi]; exact hpc)
    · rw [hs] at hpc
      exact hcall l hl lb n B hs hB st' hm hc hpc

/-- **A leaf at a cut**: the leaf of a `walkOk` walk at a cut `B` of `Bs`, `B` under the ghosts the
leaf gives (`σOf`); its writes on the heap regions in the heap part (`hH`), `B`'s new regions,
extra aliases and bounds and own facts given. -/
theorem b_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = some B)
    (hm : Match (A.envAt k g st.data) l.S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hH : ∀ q ∈ A.dirty.tail ++ limOf l.S, q.1 ∈ heap → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf (σOf [] A B l.S) (A.envAt k g st.data))
      (pOf (σOf [] A B l.S) [] A B))
    (hal : ∀ q ∈ B.aliases.tail,
      q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st' :=
  have hp := walkOk_parts hw
  have hk := limsOk_edge hp.2 hl hs hB
  e_step hpre hS hAs hBs hA hm hpc (Products.walkOk_edge hp.1 hl hs hB) hk.1 hk.2 hH hfr hal hbd hQ

omit [Host] in
/-- **A range's bytes**: those of a range of `lim`, one at a time. -/
theorem inLim_one {e : Env} {lim : List (Nat × Nat × Nat)} {x : BitVec 64} (h : InLim e lim x) :
    ∃ q ∈ lim, InLim e [q] x := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  exact ⟨q, hq, q, List.mem_singleton_self q, b, sz, hb, h1, h2⟩

/-- **A leaf at a cut that writes the stack, `IN_TASK`'s byte and live blocks, `PR` carried**:
`b_edge` with each of the leaf's ranges the stack's or, at `PR`'s `σ` with the part's facts `X`,
`IN_TASK`'s byte or bytes of a live block that `PoolReady` does not read (`hnew`: a `Blk`), and
`PR`'s ghosts kept (`hkeep`); the dirty ranges on the heap regions in the heap part (`hH`); `B`'s
new regions, extra aliases and bounds and the part's own facts (`hX`, given that the writes miss
`PoolReady`'s bytes) given. -/
theorem b_fresh (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = some B)
    (hm : Match (A.envAt k g st.data) l.S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hnew : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data → X σr g st.data → ∀ q ∈ limOf l.S,
      StackLim q = false → ∀ x, InLim (A.envAt k g st.data) [q] x →
        x = sc.tbs 0 + dtpoff ∨ (InRegions σr.live x ∧ ¬PoolFoot T pool wp cell sc x))
    (hkeep : ∀ j, PRG j → (σOf [] A B l.S).lookup j = none)
    (hH : ∀ q ∈ A.dirty.tail ++ limOf l.S, q.1 ∈ heap → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf (σOf [] A B l.S) (A.envAt k g st.data))
      (pOf (σOf [] A B l.S) [] A B))
    (hal : ∀ q ∈ B.aliases.tail,
      q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      (∀ x, PoolFoot T pool wp cell sc x → st'.data.dmem.get? x = st.data.dmem.get? x) →
      X' σr (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st' := by
  have hp := walkOk_parts hw
  have hkb := (limsOk_edge hp.2 hl hs hB).1
  have hok := Products.walkOk_edge hp.1 hl hs hB
  have hb := hA.p.1
  have hb' : Base m0 (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data :=
    hb.next (fun j hj => gOf_base hkb hj) (hm.df.trans hb.df)
  have hR : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data → X σr g st.data → ∀ x,
      InLim (A.envAt k g st.data) (limOf l.S) x → scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff ∨
        (InRegions σr.live x ∧ ¬PoolFoot T pool wp cell sc x) := fun σr hrt hx x hR => by
    obtain ⟨q, hq, hx1⟩ := inLim_one hR
    cases hst : StackLim q
    · exact .inr (hnew σr hrt hx q hq hst x hx1)
    · exact .inl (E.stackLim_scratch hpre hS hAs hA.fixed hb (by simpa using hst) hx1)
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  /- the writes miss `PoolReady`'s bytes -/
  have hc : ∀ x, PoolFoot T pool wp cell sc x → st'.data.dmem.get? x = st.data.dmem.get? x := by
    obtain ⟨σr, hrt, -, -, hx⟩ := hA.p.2.rt
    refine fun x hf => hso x fun hw => ?_
    rcases hR σr hrt hx x hw with h | rfl | ⟨-, h⟩
    · exact PoolFoot.not_stack hpre h hf
    · exact (task_off hpre).2.1 hf
    · exact h hf
  exact b_edge hpre hS hAs hBs hA hw hl hs hB hm hpc hH hfr hal hbd
    (PR.fresh hpre hA.p.2 hb' (fun j hj => gOf_keep (hkeep j hj)) (hm.kept_ro hA.wf) hso hR
      fun σr h1 h2 => hX σr h1 h2 hc)

/-- **A leaf at a cut that writes only the stack, `PR` carried**: `b_fresh` with the leaf's ranges
the stack's (`hstk`); `A`'s own dirty ranges on the heap regions in the heap part (`hH`). -/
theorem b_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = some B)
    (hm : Match (A.envAt k g st.data) l.S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hstk : ∀ q ∈ limOf l.S, StackLim q = true)
    (hkeep : ∀ j, PRG j → (σOf [] A B l.S).lookup j = none)
    (hH : ∀ q ∈ A.dirty.tail, q.1 ∈ heap → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf (σOf [] A B l.S) (A.envAt k g st.data))
      (pOf (σOf [] A B l.S) [] A B))
    (hal : ∀ q ∈ B.aliases.tail,
      q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      (∀ x, PoolFoot T pool wp cell sc x → st'.data.dmem.get? x = st.data.dmem.get? x) →
      X' σr (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st' := by
  refine b_fresh hpre hS hAs hBs hA hw hl hs hB hm hpc
    (fun _ _ _ q hq hf => absurd (hstk q hq) (by rw [hf]; decide)) hkeep (fun q hq hh => ?_) hfr hal hbd hX
  rcases List.mem_append.mp hq with hq | hq
  · exact hH q hq hh
  · exact absurd hh (stackLim_not_heap (hstk q hq))

/-- The ghosts after the call returning to `n` in tree `t`. -/
abbrev σB (t n : Nat) (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  σOf (exOf (callee t n).res (callee t n).resM) A B S

/-- **A call leaf**: the leaf of a `walkOk` walk at a call of `lb` returning to a cut `B` of `Bs`;
the callee's contract `hspec`, then `B` under the ghosts the leaf gives (`σB`) and the call's
results (`callee t n`); the leaf's and the callee's writes on the heap regions in the heap part
(`hH`); the callee's effect, `B`'s new regions, extra aliases and bounds and own facts given after
the call. -/
theorem b_call (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {lb : Label} {n : Nat} (hs : l.stop = .call lb n) (hB : Bs.find? (·.i == n) = some B)
    (hm : Match (A.envAt k g st.data) l.S st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb n))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! lb) Pc Qc) (hPc : Pc st1.data)
    (hH : ∀ q ∈ A.dirty.tail ++ (limOf l.S ++ (callee t n).clim), q.1 ∈ heap →
      ∀ x, InLim (A.envAt k g st.data) [q] x → Hp S σ0 T pool wp sc a m0 g x)
    {Rc : BitVec 64 → Prop}
    (hC : ∀ st2 : MachineState, Qc st1.data st2.data →
      let g' := gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) st2.data
      CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B g'
        (pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B) (callee t n).clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B g'
        (pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B) ∧
      (∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k g' st2.data) =
        (B.envAt k g' st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17, (q.1.eval (B.envAt k g' st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' g' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ Q' g d)
      (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hp := walkOk_parts hw
  obtain ⟨hk, hr, hL⟩ := limsOk_call hp.2 hl hs hB
  have hok := Products.walkOk_call hp.1 hl hs hB
  have hi : B.i = n := by have h := List.find?_some hB; simpa using h
  rw [← hi] at hpc
  exact e_call hpre hS hAs hBs hA hm hpc hspec hPc (σ := σB t n A B l.S) (res := (callee t n).res)
    (resM := (callee t n).resM) (p := pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B)
    (lim := limOf l.S) (clim := (callee t n).clim) hok hk hr hL hH hC

end

end

end ProverAsm.Bus.X64.Products.RL.B
