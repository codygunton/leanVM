module

public import ProverAsm.Layout.X64.Build.D2.Cuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs

/-!
# The pad tail's dispatch (D2): what its cuts know (x86-64)

`Tail … J g d`: the facts of S2's end (`PE`) with the first `J` words of `q`'s rest zeroed. The buffers are said at S2's
end (`BufMem` at an earlier state): D2 writes no other byte of theirs.

- `Tail.of_PE`, `Tail.done`: at S2's end nothing is zeroed; with all of the rest zeroed, `splitStack`'s buffers (`PS`).
- `Tail.step`: across code that keeps the live blocks and, but for the words of the rest, their bytes.
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.X64.Build.T
open ProverAsm.Layout.X64.Build.Jobs.PadTail (padTail_bufMem)
open ProverAsm.Model.Witness.Columns (Win Bufs splitStack committedLen carve placedOrder)

@[expose] public section

/-- **The facts of D2's cuts**, the first `J` words of `q`'s rest zeroed. -/
structure Tail [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (k : Nat)
    (tb it : BitVec 64) (m0 : MachineData) (J : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : BaseK (threadsOf cold T) k a tb it m0 g d
  rest : ∃ wins placed, carve (g 94).toNat (placedOrder a.stackLayout.placements)
      (Array.replicate a.stackLayout.placements.length Win.empty) 0 =
      some (wins, placed) ∧ g 182 = g 95 + BitVec.ofNat 64 (8 * placed) ∧ (g 183).toNat = (g 94).toNat - placed ∧
    ∃ σc dc ba σ, BufMem σ0 m0 a g ba (bufs0 (g 94).toNat (stepsOf a)) wins σc dc ∧
      PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines [] (fun _ ↦ False) σ d ∧
      (∀ x ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)), 0 < x.2 → x ∈ σ.live) ∧
      (∀ x ∈ keptB g, ∀ q, InRange x.1 x.2 q → d.dmem.get? q = dc.dmem.get? q)
  zero : ∀ i < J, WordAt d.dmem (g 182 + BitVec.ofNat 64 (8 * i)) 8 0

end

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {T : Nat} {cold : Option Nat} {pool wp cell : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {k : Nat}
  {tb it : BitVec 64} {m0 : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData} {J J' : Nat}

/-- `PE` reads nothing of ghost 91. -/
theorem pe_set91 {x : BitVec 64} (hP : PEAt cold rt S σ0 T pool wp cell sc a k tb it m0 g d) : PEAt cold rt S σ0 T pool
    wp cell sc a k
    tb it m0 (setG g 91 x) d := by
  obtain ⟨⟨⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c5', c6, c7, c8, c9⟩, wins, placed, h1, h2, h3, σ, ba, P,
      ⟨x1, x2, x3, x4, x5, x6, x7⟩⟩ := hP
  exact ⟨⟨⟨b1, b2, b3, b4, fun j h1 h2 ↦ (setG_ne (by omega)).trans (b5 j h1 h2), b6⟩, c1, c2, c3, c4, c5, c5', c6, c7,
      c8,
    fun j hj ↦ by rw [setG_ne (by rintro rfl; revert hj; decide)]; exact c9 j hj⟩, wins, placed, h1, h2, h3, σ, ba,
    P, ⟨x1, x2, x3, x4, x5, x6, x7⟩⟩

theorem Tail.of_PE (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hP : PEAt cold rt S σ0 T pool wp
    cell sc a k
    tb it m0 g d) (h91 : g 91 = pubW m0) :
    Tail cold rt S σ0 T pool wp cell sc a k tb it m0 0 g d := by
  obtain ⟨hB, wins, placed, h1, h2, h3, σ, ba, P, hb⟩ := hP
  exact ⟨⟨hB, h91⟩, ⟨wins, placed, h1, h2, h3, σ, d, ba, σ, hb, P.toL h, fun x hx h0 ↦ (hb.fresh x hx h0).1,
      fun _ _ _ _ ↦ rfl⟩,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- **With all of the rest zeroed** the memory holds `splitStack`'s buffers. -/
theorem Tail.done (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (H : Tail cold rt S σ0 T pool wp
    cell sc a k
    tb it m0 J g d)
    (hJ : (g 183).toNat ≤ J) : PSk cold rt S σ0 T pool wp cell sc a k tb it m0 g d := by
  obtain ⟨hB, ⟨wins, placed, h1, h2, h3, σc, dc, ba, σ, hb, P, hl, hs⟩, hz⟩ := H
  obtain ⟨b, hsp, hbm⟩ := padTail_bufMem (σ' := σ) (d' := d) hb h1 h2 h3
    (fun x hx h0 ↦ ⟨hl x hx h0, (P.rt.1.2.1.2.2 x (hl x hx h0)).1⟩)
    (fun x hx i hi ↦ hs x (List.mem_cons_of_mem _ hx) _ (inR _ hi)) fun i hi ↦ hz i (by omega)
  exact ⟨⟨hB.toBaseE, b, wins, hsp, σ, ba, P.toPast h, hbm⟩, hB.pub⟩

/-- A word of the rest is in `q`'s block. -/
theorem Tail.word (H : Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g d) (h0 : 0 < (g 183).toNat) :
    ∃ placed, g 182 = g 95 + BitVec.ofNat 64 (8 * placed) ∧ placed + (g 183).toNat = (g 94).toNat ∧ ∃ σ,
      PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines [] (fun _ ↦ False) σ d ∧ (g 95,
          8 * (g 94).toNat) ∈ σ.live ∧
      ∀ q, InRange (g 95) (8 * (g 94).toNat) q → σ0.own q ∨ Unm m0 q := by
  obtain ⟨hB, ⟨wins, placed, h1, h2, h3, σc, dc, ba, σ, hb, P, hl, hs⟩, hz⟩ := H
  have hm : (g 95, 8 * (g 94).toNat) ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)) := by
    unfold blocksE BufAddrs.blocks
    rw [← hb.q, show 8 * (g 94).toNat = 8 * (bufs0 (g 94).toNat (stepsOf a)).q.size by simp [bufs0]]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ List.mem_cons_self))))
  exact ⟨placed, h2, by omega, σ, P, hl _ hm (by show 0 < 8 * (g 94).toNat; omega), fun q hq ↦ (hb.byte hm hq).2.1⟩

/-- **The kept blocks' bytes** were the runtime's at the start or not data memory, and are none of `q`'s. -/
theorem Tail.blocks (H : Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g d) {x : BitVec 64 × Nat}
    (hx : x ∈ keptB g)
    {q : BitVec 64}
    (hq : InRange x.1 x.2 q) : (σ0.own q ∨ Unm m0 q) ∧ ¬ InRange (g 95) (8 * (g 94).toNat) q := by
  obtain ⟨-, ⟨wins, placed, -, -, -, σc, dc, ba, σ, hb, -, -, -⟩, -⟩ := H
  have hqb : (g 95, 8 * (g 94).toNat) ∈ ba.blocks (bufs0 (g 94).toNat (stepsOf a)) := by
    unfold BufAddrs.blocks
    rw [← hb.q, show 8 * (g 94).toNat = 8 * (bufs0 (g 94).toNat (stepsOf a)).q.size by simp [bufs0]]
    exact List.mem_append_left _ List.mem_cons_self
  have hap := hb.apart
  unfold blocksE at hap
  have a1 := List.pairwise_cons.1 hap
  have a2 := List.pairwise_cons.1 a1.2
  have a3 := List.pairwise_cons.1 a2.2
  have a4 := List.pairwise_cons.1 a3.2
  simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(hb.byte (by simp [blocksE]) hq).2.1,
      a1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqb))) q hq⟩
  · exact ⟨(hb.byte (by simp [blocksE]) hq).2.1, a2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqb)) q hq⟩
  · exact ⟨(hb.byte (by simp [blocksE]) hq).2.1, a3.1 _ (List.mem_cons_of_mem _ hqb) q hq⟩
  · exact ⟨(hb.byte (by simp [blocksE]) hq).2.1, a4.1 _ hqb q hq⟩

/-- **The tail opened**: a runtime of the facts, the blocks live and handed out along the build, and the facts again
across code that keeps the
blocks' bytes but for words of the rest, the ghosts below `260` kept, the runtime and the live blocks as the code leaves
them. -/
theorem Tail.open (H : Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g d) :
    ∃ σ, PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines [] (fun _ ↦ False) σ d ∧
      (∀ x, x ∈ keptB g ∨ x = (g 95, 8 * (g 94).toNat) → 0 < x.2 → x ∈ σ.live ∧ ∃ dc σc, FreshK σ0 σc m0 x dc) ∧
      ∀ {J' g' d'}, (∀ j < 260, g' j = g j) → d'.df = d.df →
        (∃ σ', PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines [] (fun _ ↦ False) σ' d' ∧
          ∀ b ∈ σ.live, (∃ dc σc, FreshK σ0 σc m0 b dc) → 0 < b.2 → b ∈ σ'.live) →
        (∀ x ∈ keptB g, ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q) →
        (∀ i < J', WordAt d'.dmem (g 182 + BitVec.ofNat 64 (8 * i)) 8 0) → Tail cold rt S σ0 T pool wp cell sc a k tb
            it m0
            J' g' d' := by
  obtain ⟨hB, ⟨wins, placed, h1, h2, h3, σc, dc, ba, σ, hb, P, hl, hsd⟩, -⟩ := H
  refine ⟨σ, P, fun x hx h0 ↦ ?_, ?_⟩
  · have hm : x ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)) := by
      rcases hx with hx | rfl
      · simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [blocksE]
      · unfold blocksE BufAddrs.blocks
        rw [← hb.q, show 8 * (g 94).toNat = 8 * (bufs0 (g 94).toNat (stepsOf a)).q.size by simp [bufs0]]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _
          List.mem_cons_self))))
    exact ⟨hl x hm h0, dc, σc, hb.fresh x hm h0⟩
  intro J' g' d' he hdf hP hs hz
  obtain ⟨σ', P', hl'⟩ := hP
  have hbl : ∀ b, blocksE g' ba b = blocksE g ba b := fun b ↦ by
    unfold blocksE gbOf
    rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  have hkb : keptB g' = keptB g := by
    unfold keptB gbOf
    rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  refine ⟨?_, ⟨wins, placed, by rw [he 94 (by omega)]; exact h1, by rw [he 182 (by omega), he 95 (by omega)]; exact h2,
    by rw [he 183 (by omega), he 94 (by omega)]; exact h3, σc, dc, ba, σ', ?_, P', fun x hx h0 ↦ ?_, fun x hx q hq ↦
         ?_⟩,
    fun i hi ↦ by rw [he 182 (by omega)]; exact hz i hi⟩
  · exact hB.keep (fun j hj ↦ he j (by omega)) hdf (hs (gbOf g) List.mem_cons_self)
  · obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := hb
    exact ⟨by rw [he 95 (by omega)]; exact x1, by rw [he 98 (by omega)]; exact x2, by rw [he 99 (by omega)]; exact x3,
      by rw [he 94 (by omega), hbl]; exact x4, by rw [he 94 (by omega), hbl]; exact x5, by
                                                    rw [he 173 (by omega)]; exact x6,
      by rw [he 94 (by omega)]; exact x7⟩
  · rw [he 94 (by omega), hbl] at hx
    exact hl' x (hl x hx h0) ⟨dc, σc, hb.fresh x hx h0⟩ h0
  · rw [hkb] at hx
    exact (hs x hx q hq).trans (hsd x hx q hq)

/-- `Tail.open` for code that the facts at any runtime allow. -/
theorem Tail.step (H : Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g d) (he : ∀ j < 260, g' j = g j)
    (hdf : d'.df = d.df)
    (hP : ∀ σ, PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines [] (fun _ ↦ False) σ d →
      (0 < (g 94).toNat → (g 95, 8 * (g 94).toNat) ∈ σ.live) → ∃ σ',
          PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines []
          (fun _ ↦ False) σ' d' ∧
        ∀ b ∈ σ.live, (∃ dc σc, FreshK σ0 σc m0 b dc) → 0 < b.2 → b ∈ σ'.live)
    (hs : ∀ x ∈ keptB g, ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q)
    (hz : ∀ i < J', WordAt d'.dmem (g 182 + BitVec.ofNat 64 (8 * i)) 8 0) : Tail cold rt S σ0 T pool wp cell sc a k tb
        it m0
    J' g' d' := by
  obtain ⟨σ, P, hl, K⟩ := H.open
  exact K he hdf (hP σ P fun h0 ↦ (hl _ (.inr rfl) (by show 0 < 8 * (g 94).toNat; omega)).1) hs hz

/-- The facts in other ghosts from `260` on. -/
theorem Tail.congr (H : Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g d) (he : ∀ j < 260, g' j = g j) :
    Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g' d :=
  H.step he rfl (fun σ P _ ↦ ⟨σ, P, fun _ hb _ _ ↦ hb⟩) (fun _ _ _ _ ↦ rfl) H.zero

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D2.Tail.step
#guard_axioms ProverAsm.Layout.X64.Build.D2.Tail.done

end ProverAsm.Layout.X64.Build.D2
