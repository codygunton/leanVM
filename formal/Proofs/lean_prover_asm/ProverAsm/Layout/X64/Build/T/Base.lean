module

public import ProverAsm.Layout.X64.Build.S2End
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs

/-!
# The facts that all parts from S2's end on keep (x86-64)

- `BaseE.keep`: `BaseE` across code that keeps `g_powers`' words, in ghosts that agree below `200`.
- `BufMem.keep`: the model's buffers in memory, with other windows, across code that keeps the blocks' bytes but for the
windows' block.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Buf Win Bufs)
open LeanVM.Parameters
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)
open ProverAsm.Layout.X64.Build.Jobs.PadTail (vecX_of_eq)
open ProverAsm.Commit.X64.Keep (ksAt_agree)

public section

section
variable [Host] {σ0 σ σ' : RtState} {T k : Nat} {cold : Option Nat} {a : BuildArgs} {tb it : BitVec 64} {m0 d d' : MachineData}
    {g g' : Nat → BitVec 64}

/-- The caller's frame word `472(%rsp)` (the prover's `&public_input`), which the build keeps. -/
@[expose] def pubW (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + 472#64) 8)

/-- **`BaseE`, and the caller's word at ghost 91.** -/
structure BaseK (T k : Nat) (a : BuildArgs) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop
    extends BaseE (threadsOf cold T) k a tb it m0 g d where
  pub : g 91 = pubW m0

theorem BaseE.keep (hB : BaseE (threadsOf cold T) k a tb it m0 g d) (he : ∀ j < 200, g' j = g j) (hdf : d'.df = d.df)
    (hs : ∀ q, InRange (gbOf g).1 (gbOf g).2 q → d'.dmem.get? q = d.dmem.get? q) : BaseE (threadsOf cold T) k a tb it m0 g' d' := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c5', c6, c7, c8, c9⟩ := hB
  refine ⟨⟨hdf.trans b1, by rw [he 18 (by omega)]; exact b2, by rw [he 19 (by omega)]; exact b3, by
      rw [he 56 (by omega)]; exact b4,
    fun j h1 h2 ↦ by rw [he j (by omega)]; exact b5 j h1 h2, by rw [he 26 (by omega), he 22 (by omega)]; exact b6⟩, by
                                                                  rw [he 23 (by omega)]; exact c1,
    by rw [he 84 (by omega), he 85 (by omega)]; exact c2, by rw [he 87 (by omega)]; exact c3, by
                                                               rw [he 165 (by omega)]; exact c4,
    by rw [he 96 (by omega)]; exact c5, by rw [he 93 (by omega)]; exact c5', by rw [he 94 (by omega)]; exact c6, ?_,
    by rw [he 100 (by omega), he 24 (by omega)]; exact c8, fun j hj ↦ by
      have : j < 200 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
      rw [he j (by omega)]; exact c9 j hj⟩
  have hn : nOf g' = nOf g := by unfold nOf; rw [he 26 (by omega)]
  rw [hn]
  intro i hi
  rw [he 22 (by omega)]
  refine (c7 i hi).of_agree fun j hj ↦ hs _ ?_
  rw [add_ofNat_add]
  have hlt : 8 * i + j < 8 * (g 26).toNat := by unfold nOf at hi; omega
  exact inR _ hlt

theorem BaseK.keep (hB : BaseK (threadsOf cold T) k a tb it m0 g d) (he : ∀ j < 200, g' j = g j) (hdf : d'.df = d.df)
    (hs : ∀ q, InRange (gbOf g).1 (gbOf g).2 q → d'.dmem.get? q = d.dmem.get? q) : BaseK (threadsOf cold T) k a tb it m0 g' d' :=
  ⟨hB.toBaseE.keep he hdf hs, (he 91 (by omega)).trans hB.pub⟩

/-- **D2's end's facts** (`PS`), with the caller's word. -/
@[expose] def PSk (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (k : Nat)
    (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS cold rt S σ0 T pool wp cell sc a k tb it m0 g d ∧ g 91 = pubW m0

end

section
variable [Kraken.Labels] {σ0 σ σ' : RtState} {a : BuildArgs} {m0 d d' : MachineData} {g g' : Nat → BitVec 64}
    {ba : BufAddrs} {b : Bufs}
  {wins wins' : Array Win}

/-- **The buffers with other windows**, across code that keeps the blocks' bytes but for the windows' block. -/
theorem BufMem.keep (hb : BufMem σ0 m0 a g ba b wins σ d) (he : ∀ j < 200, g' j = g j)
    (hl : ∀ x ∈ blocksE g ba b, 0 < x.2 → x ∈ σ'.live ∧ Mapped d'.dmem x.1 x.2)
    (hs : ∀ x ∈ blocksE g ba b, x ≠ (g 173, 16 * nCols) → ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q)
    (hw : WinsAt d'.dmem (g 173) ba wins') : BufMem σ0 m0 a g' ba b wins' σ' d' := by
  obtain ⟨x1, x2, x3, x4, x5, x6, ⟨y1, y2, y3⟩⟩ := hb
  have h36 : keccakOutputWords = 36 := by decide
  have h27 : keccakInputWords = 27 := by decide
  -- a block of the list with a byte is not the windows' when it differs from it
  have hne : ∀ x ∈ ba.blocks b, ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q := fun x hx q hq ↦ by
    have hap := (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 x5).2).2).2).1 x
        hx
    exact hs x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
        (fun he ↦ hap q (by rw [he] at hq; exact hq) hq)
      q hq
  have h98 : ∀ q, InRange (g 98) 864 q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦
    hs (g 98, 864) (by simp [blocksE]) (fun he ↦ absurd (show 864 = 16 * nCols from congrArg Prod.snd he) (by decide)) q
        hq
  have h99 : ∀ q, InRange (g 99) 648 q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦
    hs (g 99, 648) (by simp [blocksE]) (fun he ↦ absurd (show 648 = 16 * nCols from congrArg Prod.snd he) (by decide)) q
        hq
  have slot : ∀ {p : BitVec 64} {n : Nat}, (p, 8 * n) ∈ ba.blocks b → ∀ {j : Nat} {v : K}, j < n →
      KsAt d.dmem (off p (8 * j)) [v] →
      KsAt d'.dmem (off p (8 * j)) [v] := fun {p n} hx {j v} hj hk ↦ ksAt_agree hk fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    rw [List.length_singleton] at hi
    refine hne _ hx _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  have ge : ∀ {l : Array (Array (Option K))} {w j : Nat} {v : K}, (l.getD w #[])[j]? = some (some v) → w < l.size ∧
      j < (l.getD w #[]).size :=
    fun {l w j v} h ↦ by
      have hj := (Array.getElem?_eq_some_iff.1 h).1
      refine ⟨?_, hj⟩
      rcases Nat.lt_or_ge w l.size with hw | hw
      · exact hw
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hw] at hj
        exact absurd hj (Nat.not_lt_zero _)
  have hbl : blocksE g' ba b = blocksE g ba b := by
    unfold blocksE gbOf
    rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  refine ⟨by rw [he 95 (by omega)]; exact x1, fun w hw ↦ ?_, fun v hv ↦ ?_, fun x hx h0 ↦ ?_, by rw [hbl]; exact x5,
    by rw [he 173 (by omega)]; exact hw, fun j v h ↦ ?_, fun w j v h ↦ ?_, fun w j v h ↦ ?_⟩
  · rw [he 98 (by omega)]
    refine vecX_of_eq (x2 w hw) fun i hi ↦ h98 _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rw [he 99 (by omega)]
    refine vecX_of_eq (x3 v hv) fun i hi ↦ h99 _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rw [hbl] at hx
    obtain ⟨-, f2, -, f4, f5⟩ := x4 x hx h0
    exact ⟨(hl x hx h0).1, f2, (hl x hx h0).2, f4, f5⟩
  · exact slot (List.mem_append_left _ List.mem_cons_self) (Array.getElem?_eq_some_iff.1 h).1 (y1 j v h)
  · obtain ⟨h1, h2⟩ := ge h
    exact slot (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨w, List.mem_range.2 h1, rfl⟩))) h2
        (y2 w j v h)
  · obtain ⟨h1, h2⟩ := ge h
    exact slot (List.mem_append_right _ (List.mem_map.2 ⟨w, List.mem_range.2 h1, rfl⟩)) h2 (y3 w j v h)

end

end

end ProverAsm.Layout.X64.Build
