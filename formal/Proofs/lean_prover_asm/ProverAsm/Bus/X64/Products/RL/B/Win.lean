module

public import ProverAsm.Bus.X64.Products.RL.B.WinOk
public import ProverAsm.Bus.X64.Products.RL.B.Step
public import ProverAsm.Bus.X64.Products.RL.E.Tags

/-!
# `RL`'s scalar message (part b): an edge into or out of a window

A cut of part b may hold a window, its own region 1 (region 26), in a block part b holds (`WinIn`):
a `coarsen`'s run of the runs it reads (read-only), its `malloc(64)` block, the slot it pushes into
(born, placed by an alias). `b_win` is a leaf of a `walkOk` walk from such a cut or a `Plain` one to
such a cut or a `Plain` one that writes the stack, `IN_TASK`'s byte and the source's window
(`winOk`): `b_fresh` with the window's bytes a live `Blk` (`winIn_byte`), the target's window new in
its block (`fresh2_win`), its aliases by the leaf's ghosts (`alOk_alias`), part b's facts carried
(`xb_edge`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN

@[expose] public section

/-- **A window in a block**: `C`'s region 26 (`n` bytes from the ghost `u`), if it has one, within a
live block that `bk` allows, at ghosts `g`. -/
def WinIn (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64) (C : Cut2) : Prop :=
  ∀ u n, C.rs[26]? = some (u, n) →
    ∃ b ∈ σ.live, bk b ∧ b.1.toNat ≤ (g u).toNat ∧ (g u).toNat + n ≤ b.1.toNat + b.2

/-- A cut with no window has its block. -/
theorem winIn_none {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g : Nat → BitVec 64} {C : Cut2}
    (h : C.rs.length ≤ 26) : WinIn bk σ g C := fun _ _ hr => by
  rw [List.getElem?_eq_none h] at hr; cases hr

/-- **A byte of the window**: a byte of a range of `A`'s region 26 within its size is in its block. -/
theorem winIn_byte [Host] {k : Nat} {bk : BitVec 64 × Nat → Prop} {σ : RtState} {A : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hw : WinIn bk σ g A) (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2)
    {q : Nat × Nat × Nat} (hq1 : q.1 = 26) (hq : q.2.2 ≤ sizeAt A.toCut 26) {x : BitVec 64}
    (hxq : InLim (A.envAt k g d) [q] x) : ∃ b ∈ σ.live, bk b ∧ InRange b.1 b.2 x := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hxq
  rw [List.mem_singleton] at hq'
  subst hq'
  have hb' : (A.regions g)[q'.1]? = some (b, sz) := hb
  rw [hq1, Cut.regions_get] at hb'
  cases hr : A.rs[26]? with
  | none => rw [hr] at hb'; cases hb'
  | some p =>
    rw [hr] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have e : sizeAt A.toCut 26 = p.2 := by
      unfold sizeAt; rw [show A.toCut.rs = A.rs from rfl, hr]; rfl
    rw [e] at hq
    obtain ⟨c, hlv, hbk, hlo, hhi⟩ := hw p.1 p.2 hr
    have hn := hnw c hlv
    unfold NoWrap at hn
    exact ⟨c, hlv, hbk, (inRange_iff hn).mpr (by omega)⟩

section
variable [Host] {k t : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf into or out of a window**: a leaf of a `walkOk` and `winOk` walk of tree `t` from `A` at
a cut `B` (each with `Plain`'s regions and at most a window after them), `PR` and part b's facts
carried. `A`'s window lies in a block part b holds (`hwA`), and `B`'s under the leaf's ghosts,
its aliases holding (`hwB`). -/
theorem b_win (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hArs : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 26 ≤ r) (hAd : A.dirty = [(0, 0, 48), (24, 0, 1)])
    (hBs : Std B) (hBrs' : ∃ t, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (hBrs : B.rs.length ≤ 26 ∨ ∃ u n, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(u, n)] ∧ 0 < n ∧
      26 ∈ B.born)
    (hBal : ∃ al, B.aliases = (.ptr 8 (-8), 9, 0) :: psA ++ al) (hBbd : B.bounds.drop 17 = [])
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true)
    {outs : List Nat} (hwin : winOk A Bs outs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {n : Nat} (hs : l.stop = .at n)
    (hB : Bs.find? (·.i == n) = some B) (hm : Match (A.envAt k g st.data) l.S st'.data)
    (hc : CondsOk (A.envAt k g st.data) l.conds) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hwA : ∀ σr (d : MachineData), (∀ b ∈ σr.live, NoWrap b.1 b.2) →
      XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i σr g d → WinIn (Blk σ0 m0 T pool wp cell sc a) σr g A)
    (hwB : ∀ σr (d : MachineData), (∀ b ∈ σr.live, NoWrap b.1 b.2) →
      XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i σr (gOf (σOf [] A B l.S) (A.envAt k g st.data)) d →
      (∀ q ∈ B.aliases.drop 2,
        q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) =
          (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) →
      WinIn (Blk σ0 m0 T pool wp cell sc a) σr (gOf (σOf [] A B l.S) (A.envAt k g st.data)) B) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
      (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st' := by
  obtain ⟨-, -, hal1, hprg, h26, hlim⟩ := winOk_leaf hwin hl hs hB
  have hkeys := (limsOk_edge (walkOk_parts hw).2 hl hs hB).1
  have h41 : g 41 = sc.tbs 0 + dtpoff := hA.p.2.inTask.2
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  /- `IN_TASK`'s byte -/
  have htask : ∀ x, InLim (A.envAt k g st.data) [(24, 0, 1)] x → x = sc.tbs 0 + dtpoff := by
    intro x hx
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hx
    rw [List.mem_singleton] at hq
    subst hq
    obtain ⟨t', ht⟩ := hArs
    have e : (A.envAt k g st.data).regions[24]? = some (g 41, 1) := by
      show (A.regions g)[24]? = _
      rw [Cut.regions_get, ht, rsP_24]; rfl
    rw [e] at hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [← h41]
    exact BitVec.eq_of_toNat_eq (by dsimp only at h1 h2; omega)
  /- the ranges: the stack, `IN_TASK`'s byte, the window -/
  have hq : ∀ q ∈ A.dirty.tail ++ limOf l.S,
      StackLim q = true ∨ q = (24, 0, 1) ∨ (q.1 = 26 ∧ q.2.2 ≤ sizeAt A.toCut 26) := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · rw [hAd, List.tail_cons, List.mem_singleton] at hq
      exact .inr (.inl hq)
    · exact hlim q hq
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA.p.2.rt
  have hnw1 : ∀ b ∈ σ1.live, NoWrap b.1 b.2 := fun b hb => (hrt1.2.1.1.2.2 b hb).2.1
  refine b_fresh hpre hS hAs hBs hA hw hl hs hB hm hpc (fun σr hrt hx q hq' hst x hxq => ?_)
    (fun j hj => prgFree_lookup hprg hj) (fun q hq' hh x hxq => ?_) ?_ ?_
    (fun q hq' => by rw [hBbd] at hq'; cases hq')
    (fun σr _ hx hpf => xb_edge hw hl hs hB hc (CellsKept.of_pool hpf) hx)
  · /- the writes: `IN_TASK`'s byte or a live block's -/
    rcases hq q (List.mem_append_right _ hq') with h | rfl | ⟨h1, h2⟩
    · rw [hst] at h; cases h
    · exact .inl (htask x hxq)
    · obtain ⟨b, hb, hbk, hin⟩ :=
        winIn_byte (hwA σr _ (fun b hb => (hrt.2.1.1.2.2 b hb).2.1) hx) (fun b hb => (hrt.2.1.1.2.2 b hb).2.1)
          h1 h2 hxq
      exact .inr ⟨⟨b, hb, hin⟩, (hbk.1 x hin).1⟩
  · /- the heap part -/
    rcases hq q hq' with h | rfl | ⟨h1, h2⟩
    · exact absurd hh (stackLim_not_heap h)
    · exact absurd hh (by decide)
    · obtain ⟨b, -, hbk, hin⟩ := winIn_byte (hwA σ1 _ hnw1 hx1) hnw1 h1 h2 hxq
      exact hbk.hp hin g
  · /- `B`'s window new -/
    refine fun r hr => ?_
    rcases hBrs with hBrs | ⟨u, n', hBrs, hn, hb26⟩
    · exact fresh2_none (by omega) r hr
    · have hxB := xb_edge hw hl hs hB hc (fun _ _ _ _ => rfl) hx1
      have hal2 : ∀ q ∈ B.aliases.drop 2,
          q.1.eval (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data) =
            (B.envAt k (gOf (σOf [] A B l.S) (A.envAt k g st.data)) st'.data).base q.2.1 +
              BitVec.ofInt 64 q.2.2 := alOk_alias hal1
      have hl26 : (baseRs ++ constRs ++ (taskG, 1) :: psR).length = 26 := by
        rw [List.length_append, baseRs_constRs_length]; rfl
      have h26' : B.rs[26]? = some (u, n') := by
        rw [hBrs, List.getElem?_append_right (by rw [hl26]), hl26]; rfl
      obtain ⟨b, hlv, hbk, hlo, hhi⟩ := hwB σ1 _ hnw1 hxB hal2 u n' h26'
      exact fresh2_win hpre hS hAs hArs hAb hA h41 hBrs hb26
        (E.regs26 hArs ⟨_, hBrs⟩ fun p hp => (E.rsP_ghost hp).elim (fun h => gOf_base hkeys h)
          fun h => by rw [h]; exact gOf_keep (prgFree_lookup hprg (by simp [PRG])))
        hbk (fun i hi => hk1 _ ((hrt1.2.1.1.2.2 _ hlv).1 i hi)) (hnw1 b hlv) hn ⟨hlo, hhi⟩ r (le_trans h26 hr)
  · /- `B`'s aliases -/
    obtain ⟨al, hal⟩ := hBal
    intro q hq'
    rw [hal, List.cons_append, List.tail_cons] at hq'
    rcases List.mem_append.mp hq' with hq' | hq'
    · exact E.psA_alias hBrs' _ _ q hq'
    · exact alOk_alias hal1 q (by rw [hal]; exact hq')

end

end

end ProverAsm.Bus.X64.Products.RL.B
