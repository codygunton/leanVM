module

public import ProverAsm.Contract.Runtime.Format
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Format

/-!
# The path of a CPU's siblings, from `format!`'s contract

`cpu_format_spec`: `CpuFormatSpec` is `FormatInnerSpec` at the template of `thread_siblings_list`'s path and one
argument, a `usize`.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverAsm.Model.Layout.Verifier (displayUsize)

@[expose] public section

/-- The template's pieces: 27 bytes, the CPU's number, 30 bytes. -/
def cpuPieces : List FmtPiece :=
  [.lit ((topoTemplate.drop 1).take 27), .arg, .lit ((topoTemplate.drop 30).take 30)]

end

public section

theorem cpuPieces_template : fmtTemplate cpuPieces = topoTemplate := by decide +kernel

/-- **The path's contract**, from `format!`'s. -/
theorem cpu_format_spec [Host] {rt : Runtime} {S S0 : Nat} (h : FormatInnerSpec rt S0) (hle : S0 ≤ S) :
    CpuFormatSpec rt S := by
  rintro σ i a m ⟨⟨⟨h1, h2, -⟩, -, -⟩, ⟨h3, h4⟩, h5, h6, ⟨h7, h8, h9⟩, ⟨h10, h10'⟩, h11⟩
  have hst := h1.1
  have hsn : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [toNat_sub_of_le hst.1]
    have hle' := hst.1
    have hlt' := hst.2.1
    omega
  have ea : BitVec.ofNat 64 a.toNat = a := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hd : BytesAt m.dmem (addrOf fmtDigitsLabel) fmtDigits := h10
  have hpre : FormatInnerPre rt S σ cpuPieces [.usize a.toNat] [(displayUsize i).toUTF8.toList] m := by
    refine ⟨h1, h2, h5, by decide +kernel, rfl, by rw [cpuPieces_template]; exact h6,
      ⟨h7, ⟨cpuDisplayLabel, List.mem_singleton_self _, h8⟩, ⟨i, by rw [ea]; exact h9, rfl⟩, trivial⟩, ⟨hd, h10'⟩,
      ⟨h3.1, h3.2.1, fun p hp ↦ ?_, h4, apart_of_off (by decide) (by omega) h3.2.1 hsn fun j hj ↦ (h3.2.2 j hj).2⟩,
      fun r hr ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_off hp
      exact (h3.2.2 j hj).1
    · -- The table's first 32 bytes are read.
      have key : ∀ n k : Nat, n ≤ k → CallerBytes σ S m r.1 k → Apart (reg m .rdi) 24 r.1 k → r.2 = n →
          Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ j < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 j) ∧
            ¬ scratchRet m S (r.1 + BitVec.ofNat 64 j) ∧ ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 j) := by
        intro n k hn g1 g2 e
        rw [e]
        exact ⟨fun j hj ↦ g1.1 j (by omega), Nat.le_trans (Nat.add_le_add_left hn _) g1.2.1, fun j hj ↦
          ⟨(g1.2.2 j (by omega)).1, (g1.2.2 j (by omega)).2, fun hin ↦
            not_inRange_of_apart h3.2.1 g1.2.1 g2 hin (inRange_at g1.2.1 (by omega))⟩⟩
      have hl : (fmtTemplate cpuPieces).length = 61 := by decide +kernel
      simp only [FmtArg.reads, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, ea, hl, fmtConstRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨g1, g2⟩ := h11 _ (.head _)
        exact key 61 61 (Nat.le_refl _) g1 g2 rfl
      · obtain ⟨g1, g2⟩ := h11 _ (.tail _ (.head _))
        exact key 16 16 (Nat.le_refl _) g1 g2 rfl
      · obtain ⟨g1, g2⟩ := h11 _ (.tail _ (.tail _ (.head _)))
        exact key 8 8 (Nat.le_refl _) g1 g2 rfl
      · obtain ⟨g1, g2⟩ := h11 _ (.tail _ (.tail _ (.tail _ (.head _))))
        exact key 200 200 (Nat.le_refl _) g1 g2 rfl
      · obtain ⟨g1, g2⟩ := h11 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        exact key 32 48 (by decide) g1 g2 rfl
  refine (FormatInnerSpec.up h hle σ _ _ _ m hpre).mono fun st hs ↦ hs.imp_left fun ⟨h12, h13, h14⟩ ↦ ⟨h12, h13, ?_⟩
  obtain ⟨hd, σ', eb, c, p, hpost, hno, ⟨w1, w2, w3, hc, -, -, -⟩, heb, hl, hh, hk⟩ := h14
  have hpos : 0 < c := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hc
  obtain ⟨-, rfl⟩ := heb.resolve_left fun h ↦ absurd h.1 (Nat.ne_of_gt hpos)
  have hz : ∀ q, InRange p c q → Zone σ [] m q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hq
    rcases ((hh _ (List.mem_singleton_self _)).2.2 j hj).1 with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
  refine ⟨σ', p, c, _, ⟨rtPost_mono hpost fun _ ↦ .inl, fun q hq ↦ ?_, fun R hR ↦ ⟨[], ?_⟩, fun b hb q hq ↦ ?_, hk, hd,
      fun b hb ↦ ?_⟩,
    hpos, w1, w2, w3, hc⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hq (hno q h)
  · rw [hl]
    exact hR.cons _
  · rw [List.mem_singleton] at hb
    subst hb
    exact hz q hq
  · rw [hl] at hb
    refine (List.mem_cons.mp hb).symm.imp id fun h q hq ↦ ?_
    subst h
    exact hz q hq

#guard_axioms cpu_format_spec

end

end ProverAsm.Runtime.Topo
