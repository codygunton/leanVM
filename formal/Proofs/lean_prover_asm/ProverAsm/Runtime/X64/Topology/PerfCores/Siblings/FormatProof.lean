module

public import Common.ByteArray
public import ProverAsm.Runtime.X64.Fmt.Spec
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Format
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The path of a CPU's siblings, from `format!`'s contract

`cpu_format_spec`: `CpuFormatSpec` from `format_inner`'s code at the template of `thread_siblings_list`'s path and one
argument, a `usize`.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverAsm.Model.Layout.Verifier (decimalDigits displayUsize)

@[expose] public section

/-- The template's pieces: 27 bytes, the CPU's number, 30 bytes. -/
def cpuPieces : List FmtPiece :=
  [.lit ((topoTemplate.drop 1).take 27), .arg, .lit ((topoTemplate.drop 30).take 30)]

end

public section

theorem cpuPieces_template : fmtTemplate cpuPieces = topoTemplate := by decide +kernel

theorem digits_length : ∀ f n : Nat, (decimalDigits f n).length ≤ f
  | 0, _ => Nat.le_refl _
  | f + 1, n => by
    unfold decimalDigits
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [List.length_append]
      exact Nat.succ_le_succ (digits_length f _)

/-- A `usize` has at most 20 digits. -/
theorem digits_le : ∀ k f n : Nat, n < 10 ^ (k + 1) → (decimalDigits f n).length ≤ k + 1
  | _, 0, _, _ => Nat.zero_le _
  | 0, f + 1, n, h => by
    unfold decimalDigits
    rw [ite_eq_left (by omega)]
    exact Nat.le_refl _
  | k + 1, f + 1, n, h => by
    unfold decimalDigits
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [List.length_append]
      exact Nat.succ_le_succ (digits_le k f _ (by rw [Nat.pow_succ] at h; omega))

/-- The path is short. -/
theorem cpu_text_le {i : Nat} (hi : i < 2 ^ 64) :
    (fmtText cpuPieces [(displayUsize i).toUTF8.toList]).length ≤ 2 ^ 60 := by
  have h1 : (displayUsize i).toUTF8.toList.length ≤ 80 := by
    have h2 : ∀ l : List Char, (String.ofList l).utf8ByteSize ≤ 4 * l.length := fun l ↦ by
      induction l with
      | nil => exact Nat.le_refl 0
      | cons c l ih =>
        rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, List.length_cons]
        have := c.utf8Size_le_four
        omega
    have h3 : (decimalDigits (i + 1) i).length ≤ 20 := digits_le 19 _ _ (Nat.lt_trans hi (by decide))
    have h4 : (displayUsize i).toUTF8.toList.length = (displayUsize i).utf8ByteSize := by
      exact String.length_toList_toUTF8 _
    exact h4 ▸ Nat.le_trans (h2 _) (by omega)
  simp only [cpuPieces, fmtText, List.length_append, List.length_take, List.length_drop, List.length_nil]
  omega

/-- **The path's contract**, from `format_inner`'s code: it returns, or an allocation failed. -/
theorem cpu_format_spec [Host] {rt : Runtime} {S S0 : Nat} (hp : X64.Fmt.FmtPlaced) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) : CpuFormatSpec rt S := by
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
    refine ⟨h1, (by call_rule h2), h5, by decide +kernel, by decide +kernel, rfl, by rw [cpuPieces_template]; exact h6,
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
  refine (X64.Fmt.formatInner_alloc hp hmal hre hmc hS hS' σ _ _ _ (by rw [cpuPieces_template]; decide)
    (cpu_text_le (lt_of_eq_of_lt h9.2.symm (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)))) m hpre).mono fun st hs ↦ hs.imp (fun ⟨h12, h13, h14⟩ ↦ ⟨h12, h13, ?_⟩) AllocStop.topo
  obtain ⟨hd, σ', eb, c, p, hpost, hno, ⟨w1, w2, w3, hc, -, -, -⟩, heb, hl, hh, hk⟩ := h14
  have hpos : 0 < c := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hc
  obtain ⟨-, rfl⟩ := heb.resolve_left fun h ↦ absurd h.1 (Nat.ne_of_gt hpos)
  have hz : ∀ q, InRange p c q → Zone σ [] m q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hq
    rcases ((hh _ (List.mem_singleton_self _)).2.2 j hj).1 with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
  refine ⟨σ', p, c, _, ⟨rtPost_mono hpost (fun _ ↦ .inl) fun _ h ↦ h.elim, fun q hq ↦ ?_, fun R hR ↦ ⟨[], ?_⟩, fun b hb q hq ↦ ?_, hk, hd,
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
