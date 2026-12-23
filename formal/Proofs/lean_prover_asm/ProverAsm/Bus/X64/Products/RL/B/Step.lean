module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import ProverAsm.Bus.X64.Products.Stops

/-!
# `RL`'s scalar message (part b): from cut to cut

A leaf of a `walkOk` walk at no cut is at a panic (`panics`, calls of stop entries or the heads of
their blocks, all `Products.panicSites`), RSP the local area's base (`walkOk_stop`); the run reaches
a stop (`leaf_panic`). A leaf at a cut is `e_step`'s (`b_edge`), a call's `e_call`'s (`b_call`).
Part b's facts (`XB`: `Owns` of the `Vec`s the cut holds, `bsS`) go along a leaf at a cut
(`xb_edge`) and a `free` (`b_free`); at the cuts holding `LS` they are `TreesLive` and the rest
(`xb_LS`).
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

/-! ### Part b's own facts: the `Vec`s it holds -/

/-- **Part b's facts at tree `t`'s cut at directive `i`**: it holds (`Owns`) the `Vec`s `bsS t i`'s
blocks. -/
def XB (t : Nat) (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Owns bk T sc (blks g (bsS t i)) σ d.dmem

/-- **Part b's facts along a leaf at a cut** (`walkOk`'s `edgeBlk`), to memory that keeps the
scratches' cells (writes off `PoolReady`'s bytes: `CellsKept.of_pool`). -/
theorem xb_edge {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) {n : Nat} (hs : l.stop = .at n) {B : Cut2} (hB : Bs.find? (·.i == n) = some B)
    {g : Nat → BitVec 64} {d d' : MachineData} (hc : CondsOk (A.envAt k g d) l.conds)
    {bk : BitVec 64 × Nat → Prop} {σr : RtState} (hkc : CellsKept T sc d.dmem d'.dmem)
    (hx : XB t T sc bk A.i σr g d) : XB t T sc bk B.i σr (gOf (σOf [] A B l.S) (A.envAt k g d)) d' :=
  (edgeBlk_owns basesOf_envAt hc (walkOk_edgeBlk hw hl hs hB) hx).keep hkc fun _ h => h

/-- **A leaf's `free`** of the block RDI points to, between two `Plain` cuts (`rl_free`), part b's
facts carried (`callBlk_free`); the call's leaf's other facts given (`hp`, `hrsp`, `hkeep`, `hex`,
`hlim`). -/
theorem b_free (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {A B : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {lb : Label} {n : Nat} (hs : l.stop = .call lb n) (hB : Bs.find? (·.i == n) = some B)
    (hlb : lb = "free") (hn0 : nNew n = 0) (hcl : (callee t n).clim = []) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) l.S st1.data) (hc : CondsOk (A.envAt k g st.data) l.conds)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb n))
    (hp : 26 ≤ pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B)
    (hrsp : l.S.reg .rsp = some (.ptr 8 (-8))) (hkeep : ∀ j, PRG j → (σB t n A B l.S).lookup j = none)
    (hex : ∀ j, PRG j → (exOf (callee t n).res (callee t n).resM).contains j = false)
    (hlim : ∀ q ∈ limOf l.S, StackLim q = true) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
      (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hp' := walkOk_parts hw
  obtain ⟨hk, hr, -⟩ := limsOk_call hp'.2 hl hs hB
  have hok := Products.walkOk_call hp'.1 hl hs hB
  simp only [callE, hcl] at hok
  have hi : B.i = n := by have h := List.find?_some hB; simpa using h
  have hcb := walkOk_callBlk hw hl hs hB
  rw [hlb, show frees "free" = true from rfl, hn0, List.drop_zero] at hcb
  obtain ⟨nb, hmem, hrest⟩ := callBlk_free basesOf_envAt hc hm hcb
  refine rl_free hpre hS hSr hfree hAp hAb hBp hA hm hrsp hlb (by rw [hi]; exact hpc) hok hp hk hr hkeep hex
    (fun q hq => .inl (hlim q (by simpa using hq))) (n := nb) (fun σ _ hx _ => ⟨(hx.live _ hmem).1, (hx.live _ hmem).2,
      hx.noLine.keep (fun _ _ _ _ => rfl) fun b hb => by rw [List.mem_singleton.mp hb]; exact hmem⟩)
    fun σ σ' st2 _ hx hlv hkc => hrest st2.data ?_
  rcases hlv with hlv | hlv
  · exact (hx.keep hkc fun b hb => by rw [hlv]; exact hb).sub (List.erase_sublist ..)
  · exact hx.free hmem hkc hlv

/-- At tree `t`'s cut `B` with `PR` and part b's facts (`XB`). -/
abbrev BAt (t k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (B : Cut2) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
      (XB t T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d) g st

/-- **A walk of tree `t` between `Plain` cuts writing only the stack** (`plainOk`): from `A` with
`PR` and part b's facts, at a cut of `tgts t` with index in `outs` with theirs (`b_stack` and
`xb_edge` at a cut, `b_free` at a `free`), or at a stop. -/
theorem b_plainWalk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {A : Cut2}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hrun : run code jumpTargets (stops t) A.i A.S = some lv)
    (hw : walkOk t A (tgts t) (some lv) = true) {outs : List Nat}
    (hpl : plainOk t A (tgts t) outs (some lv) = true) :
    Eventually (step1 Host.exe) (fun s => (∃ n ∈ outs, ∃ B, (tgts t).find? (·.i == n) = some B ∧
      BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 B s) ∨ AtStop s) st := by
  obtain ⟨hAp, hAb, hpl⟩ := plainOk_parts hpl
  refine b_walk hp hpre hS hAp.std hA hrun hw (fun _ h => .inr h)
    (fun l hl n B hs hB st' hm hc hpc => ?_) (fun l hl lb n B hs hB st1 hm hc hpc => ?_)
  · have h := hpl l hl
    simp only [plainLeaf, hs, hB, Bool.and_eq_true] at h
    obtain ⟨hst, ⟨⟨hn, hBp⟩, h26⟩, hprg⟩ := h
    have hBp := isPlain_plain hBp
    refine .done _ (.inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, b_stack hpre hS hAp.std hBp.std hA hw hl
      hs hB hm hpc (fun q hq => List.all_eq_true.mp hst q hq) (fun j hj => prgFree_lookup hprg hj)
      (fun q hq hh => ?_) (fresh2_none (by rw [hBp.length]; exact of_decide_eq_true h26)) (hBp.alias _ _)
      (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil)
      fun σr _ hx hpf => xb_edge hw hl hs hB hc (CellsKept.of_pool hpf) hx⟩)
    rw [hAp.dirty] at hq
    simp only [List.tail_cons, List.mem_singleton] at hq
    subst hq
    exact absurd hh (by decide)
  · have h := hpl l hl
    simp only [plainLeaf, hs, hB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hst, ⟨⟨⟨⟨⟨⟨⟨hn, hBp⟩, hlb⟩, hn0⟩, hcl⟩, h26⟩, hrsp⟩, hprg⟩, hex⟩ := h
    exact (b_free hpre hS hSr hfree hAp hAb (isPlain_plain hBp) hA hw hl hs hB hlb hn0
      (List.isEmpty_iff.mp hcl) hm hc hpc (of_decide_eq_true h26) hrsp (fun j hj => prgFree_lookup hprg hj)
      (fun j hj => by rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]; exact prgFree_not hex hj)
      (fun q hq => List.all_eq_true.mp hst q hq)).mono
      fun s h => .inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, h⟩

omit [Host] in
/-- **Part b's facts at a cut holding the trees' and the `SplitEq`'s `Vec`s** (`LS`: the turn's
head, after the second runs' `free`, part f's head): `TreesLive`, `SplitEqLive`, `TreesApart`, none
a scratch's line, the scratches' lines live (`owns_liveBlocks`). -/
theorem xb_LS {i : Nat} (hi : bsS t i = LS) {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} :
    XB t T sc bk i σ g d ↔ (TreesLive bk σ g ∧ SplitEqLive bk σ g) ∧ TreesApart g ∧
      NoLine T sc (liveBlocks g) d.dmem ∧ LinesLive T sc σ d.dmem := by
  rw [XB, hi, blks_LS]
  exact owns_liveBlocks

end

end

end ProverAsm.Bus.X64.Products.RL.B
