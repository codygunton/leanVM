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
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

@[expose] public section

theorem panics_sites : ∀ d ∈ panics, d ∈ panicSites := by decide

section
variable [Host] {k t : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf at a panic**: the leaf of a `walkOk` walk from a standard cut at no cut reaches a
stop. -/
theorem leaf_panic (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = none)
    (hm : Match (A.envAt k g st.data) l.S st'.data) (hpc : st'.pc = Host.addrOf (k + n)) :
    Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨hd, hrsp⟩ := walkOk_stop hw hl hs hB
  exact panic_leaf hp hpre hS hAs hA hm hrsp (panics_sites n hd) hpc

/-- **A leaf at a cut**: the leaf of a `walkOk` walk at a cut `B` of `Bs`, `B` under the ghosts the
leaf gives (`σOf`); its writes on the heap regions in the heap part (`hH`), `B`'s new regions,
extra aliases and bounds and own facts given. -/
theorem b_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = some B)
    (hm : Match (A.envAt k g st.data) l.S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hH : ∀ q ∈ A.dirty.tail ++ limOf l.S, q.1 ∈ heap → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 a) B (gOf (σOf [] A B l.S) (A.envAt k g st.data))
      (pOf (σOf [] A B l.S) [] A B))
    (hal : ∀ q ∈ B.aliases.tail,
      q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st' :=
  have hp := walkOk_parts hw
  have hk := limsOk_edge hp.2 hl hs hB
  e_step hpre hS hAs hBs hA hm hpc (Products.walkOk_edge hp.1 hl hs hB) hk.1 hk.2 hH hfr hal hbd hQ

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
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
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
      CallEff (A.envAt k g st.data) (Out σ0 S m0 a) m0 B g'
        (pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B) (callee t n).clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 a) B g'
        (pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B) ∧
      (∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k g' st2.data) =
        (B.envAt k g' st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17, (q.1.eval (B.envAt k g' st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' g' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) B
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
