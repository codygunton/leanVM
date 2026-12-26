module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopSrch0
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a new name searched in the witness (625 to 687)

- `c625_step`, `c632_miss`: an entry's length compared, its bytes compared by `bcmp`;
- `srch`: the search, to its end (`AtEnd`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl0 : List Region} {M0 : DataMem → Prop}
  {g0 g1 g : Nat → BitVec 64} {st st' : MachineState} {X : Region} {o : Nat} {e p : BitVec 64} {s : String} {v : Nat}
  {h : StrHdr} {ss : List StrE} {ps : List Nat} {tm : String → Option Nat} {we : Nat → BitVec 64 × Nat} {i : Nat}

/-- **625's step**: another length, past the entry; the same one, to `bcmp`'s return, its result zero for the name. -/
theorem c625_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hS : StrA c bl0 M0 h ss ps tm) (H : NmH c bl0 M0 X o e p s) (hW : WitOk c M0 we) (hi : i < c.n)
    (hb : ∀ j < i, c.names[j]? ≠ some s) (h135 : g 135 = c.entryAt i) (h136 : g 136 = BitVec.ofNat 64 (48 * (c.n - i)))
    (hA : AtNew k c D c625 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (s ∉ c.names ∧ ∃ g, AtNew k c D c687 g0 g1 bl0 M0 e p s v h ss ps g st') ∨
      (i + 1 < c.n ∧ (∀ j < i + 1, c.names[j]? ≠ some s) ∧ ∃ g, g 135 = c.entryAt (i + 1) ∧
        g 136 = BitVec.ofNat 64 (48 * (c.n - (i + 1))) ∧ AtNew k c D c625 g0 g1 bl0 M0 e p s v h ss ps g st') ∨
      ∃ g, g 135 = c.entryAt i ∧ g 136 = BitVec.ofNat 64 (48 * (c.n - i)) ∧
        ((g 137).setWidth 32 = 0 ↔ c.names[i]? = some s) ∧ AtNew k c D c632 g0 g1 bl0 M0 e p s v h ss ps g st') st := by
  have hP := hA.at'.p
  have hrs : c625.rs = baseRs ++ [(52, 32), (156, 16), (135, 48)] := rfl
  obtain ⟨k0, k1, k2⟩ := ok_c625
  obtain ⟨r0, r1, r2, r3⟩ := call_c625_2
  have hni : c.names[i]? = some c.names[i] := List.getElem?_eq_getElem hi
  have hr12 : (c625.envAt k g st.data).regions[12]? = some (g 135, 48) := rfl
  have b12 : (c625.envAt k g st.data).base 12 = c.entryAt i := (Env.base_eq hr12).trans h135
  obtain ⟨q, w8, w16, -, hqw⟩ := hW.ref _ hP.mem.1 i hi
  rw [BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 16 from by decide] at w16
  have l8 : (c625.envAt k g st.data).load 12 8 8 = q := by
    rw [load12 b12 rfl (v := q.toNat) w8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l16 : (c625.envAt k g st.data).load 12 16 8 = BitVec.ofNat 64 c.names[i].utf8ByteSize := load12 b12 rfl w16
  have hsz : s.utf8ByteSize < 2 ^ 64 := Nat.lt_trans H.lt (by decide)
  have hnz : c.names[i].utf8ByteSize < 2 ^ 64 := Nat.lt_trans (he.nameLen i hi) (by decide)
  have hlen : (SBool.not (.cmp .eq .W64 (.load 12 16 8) (.var 94))).eval (c625.envAt k g st.data) =
      !decide (c.names[i].utf8ByteSize = s.utf8ByteSize) := by
    show (!(low .W64 ((c625.envAt k g st.data).load 12 16 8) == low .W64 (g 94))) = _
    rw [low_W64, low_W64, l16, hA.new.len]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨ofNat_eq hnz hsz, fun h ↦ by rw [h]⟩
  have hne : (!decide (c.names[i].utf8ByteSize = s.utf8ByteSize)) = true → c.names[i]? ≠ some s := fun h h' ↦ by
    rw [hni] at h'
    rw [Option.some.inj h'] at h
    simp at h
  refine At2.walk hp hA.at' wk625 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ((srch_next he hS (A := c625) rfl rfl rfl hA hm hi hb (hne (hlen.symm.trans hc.2.1)) h135 h136
      (.inl ⟨hc.1, k0, hpc⟩)).imp_right .inl)
  · exact .done _ ((srch_next he hS (A := c625) rfl rfl rfl hA hm hi hb (hne (hlen.symm.trans hc.2.1)) h135 h136
      (.inr ⟨hc.1, k1, hpc⟩)).imp_right .inl)
  · have heq : c.names[i].utf8ByteSize = s.utf8ByteSize := by
      have h1 := hlen.symm.trans hc.1
      rwa [Bool.not_eq_false', decide_eq_true_iff] at h1
    have hmem1 := (hP.leaf (g' := g) he hrs hA.at' hS.heldM hm (callOk2_within k2) fun _ _ ↦ rfl).mem.1
    have hdi : reg st1.data .rdi = q := (hm.regs .rdi _ r1).trans l8
    have hsi : reg st1.data .rsi = p := (hm.regs .rsi _ r2).trans hA.new.ptr
    have hdx : (reg st1.data .rdx).toNat = c.names[i].utf8ByteSize := by
      rw [show reg st1.data .rdx = g 94 from hm.regs .rdx _ r3, hA.new.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz,
        heq]
    have hwp : NoWrap p s.utf8ByteSize := by
      by_cases h0 : 0 < s.utf8ByteSize
      · exact (H.area h0).2.1
      · unfold NoWrap
        have := p.isLt
        omega
    obtain ⟨q', w8', -, wb, -⟩ := hW.ref _ hmem1 i hi
    have hqq : q' = q := by
      have hs := (hP.leaf (g' := g) he hrs hA.at' hS.heldM hm (callOk2_within k2) fun _ _ ↦ rfl)
      refine BitVec.eq_of_toNat_eq (w8'.2.symm.trans (Eq.trans ?_ w8.2))
      refine ProverAsm.Runtime.wordOf_congr fun j hj ↦ ?_
      obtain ⟨σ', hrt⟩ := hP.rt
      refine held_leaf he hrs hA.at' hm (callOk2_within k2) hrt (.inr ⟨c.entryAt i, 48, (he.wit i hi).1, ?_⟩)
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
    subst hqq
    refine (bcmp_ret he hl hbcmp hdk (A := c625) (B := c632) (mA := [(135, 48)]) rfl rfl rfl rfl rfl rfl rfl
      (z := 137) (q := 13) (by decide) (by decide) (by decide) k2 (fun g' d hg a ha ↦ ?_) (fun r b2 n2 h12 hr ↦ ?_)
      hS.heldM hA.at' hP r0 hm hpc hdi hsi hdx heq hqw hwp wb (H.ref _ hmem1).2.2).mono fun st2 ⟨g', hg, hiff, hA2⟩ ↦
        .inr (.inr ⟨g', (hg 135 (by decide)).trans h135, (hg 136 (by decide)).trans h136, hiff.trans ?_,
          hA.new.of fun j hj _ ↦ hg j (by omega), hA.str.of fun j _ hj ↦ hg j (by omega), hA2⟩)
    · obtain rfl : a = (.var 135, 12, 0) := List.mem_singleton.mp ha
      exact (BitVec.add_zero _).symm
    · have hlt : r < 13 := by
        by_contra hc
        have hr' : (c625.regions g)[r]? = some (b2, n2) := hr
        rw [Cut.regions_get, List.getElem?_eq_none (show c625.rs.length ≤ r by show 13 ≤ r; omega)] at hr'
        cases hr'
      obtain rfl : r = 12 := by omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr12.symm.trans hr))
      rw [h135]
      exact fun j hj ↦ .inr (held_area (he.wit i hi).1 j hj)
    · rw [hni]
      exact ⟨fun h ↦ congrArg some h, Option.some.inj⟩

/-- **632's step** on another name: past the entry. -/
theorem c632_miss (hp : Placed code k) (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) (hi : i < c.n)
    (hb : ∀ j < i, c.names[j]? ≠ some s) (hne : c.names[i]? ≠ some s) (h135 : g 135 = c.entryAt i)
    (h136 : g 136 = BitVec.ofNat 64 (48 * (c.n - i))) (h137 : (g 137).setWidth 32 ≠ 0)
    (hA : AtNew k c D c632 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (s ∉ c.names ∧ ∃ g, AtNew k c D c687 g0 g1 bl0 M0 e p s v h ss ps g st') ∨
      (i + 1 < c.n ∧ (∀ j < i + 1, c.names[j]? ≠ some s) ∧ ∃ g, g 135 = c.entryAt (i + 1) ∧
        g 136 = BitVec.ofNat 64 (48 * (c.n - (i + 1))) ∧ AtNew k c D c625 g0 g1 bl0 M0 e p s v h ss ps g st')) st := by
  obtain ⟨k0, k1, -, -⟩ := ok_c632
  have hz : (SBool.not (zeroS (.var 137))).eval (c632.envAt k g st.data) = true := by
    show (!(zeroS (.var 137)).eval (c632.envAt k g st.data)) = true
    rw [zero32, Bool.not_eq_true']
    exact decide_eq_false h137
  refine At2.walk hp hA.at' wk632 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      trivial⟩
  · exact .done _ (srch_next he hS (A := c632) rfl rfl rfl hA hm hi hb hne h135 h136 (.inl ⟨hc.1, k0, hpc⟩))
  · exact .done _ (srch_next he hS (A := c632) rfl rfl rfl hA hm hi hb hne h135 h136 (.inr ⟨hc.1, k1, hpc⟩))
  · exact absurd (hz.symm.trans hc.2.1) (by decide)
  · exact absurd (hz.symm.trans hc.2.1) (by decide)

/-- **The search** from entry `i`. -/
theorem srch_from (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hS : StrA c bl0 M0 h ss ps tm) (H : NmH c bl0 M0 X o e p s) (hW : WitOk c M0 we) :
    ∀ (r i : Nat) (g : Nat → BitVec 64) (st : MachineState), c.n ≤ i + r → i < c.n →
      (∀ j < i, c.names[j]? ≠ some s) → g 135 = c.entryAt i → g 136 = BitVec.ofNat 64 (48 * (c.n - i)) →
      AtNew k c D c625 g0 g1 bl0 M0 e p s v h ss ps g st →
      Eventually (step1 Host.exe) (AtEnd k c D g0 g1 bl0 M0 e p s v h ss ps) st := by
  intro r
  induction r with
  | zero => exact fun i g st hr hi _ _ _ _ ↦ absurd hi (by omega)
  | succ r ih =>
    intro i g st hr hi hb h135 h136 hA
    -- past the entry
    have next : ∀ st1, ((s ∉ c.names ∧ ∃ g, AtNew k c D c687 g0 g1 bl0 M0 e p s v h ss ps g st1) ∨
        (i + 1 < c.n ∧ (∀ j < i + 1, c.names[j]? ≠ some s) ∧ ∃ g, g 135 = c.entryAt (i + 1) ∧
          g 136 = BitVec.ofNat 64 (48 * (c.n - (i + 1))) ∧ AtNew k c D c625 g0 g1 bl0 M0 e p s v h ss ps g st1)) →
        Eventually (step1 Host.exe) (AtEnd k c D g0 g1 bl0 M0 e p s v h ss ps) st1 := fun st1 h1 ↦
      h1.elim (fun h1 ↦ .done _ (.inl h1)) fun ⟨hlt, hb', g', a1, a2, hA'⟩ ↦
        ih (i + 1) g' st1 (by omega) hlt hb' a1 a2 hA'
    refine (c625_step hp he hl hbcmp hdk hS H hW hi hb h135 h136 hA).bind fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | ⟨g', a1, a2, hiff, hA'⟩
    · exact next st1 (.inl h1)
    · exact next st1 (.inr h1)
    · by_cases hs : c.names[i]? = some s
      · exact .done _ (.inr ⟨i, hs, hb, g', a1, hiff.mpr hs, hA'⟩)
      · exact (c632_miss hp he hS hi hb hs a1 a2 (fun h0 ↦ hs (hiff.mp h0)) hA').bind next

/-- **The search in the witness.** -/
theorem srch (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hS : StrA c bl0 M0 h ss ps tm) (H : NmH c bl0 M0 X o e p s) (hW : WitOk c M0 we)
    (hA : AtSrch k c D g0 g1 bl0 M0 e p s v h ss ps st) :
    Eventually (step1 Host.exe) (AtEnd k c D g0 g1 bl0 M0 e p s v h ss ps) st := by
  rcases hA with h1 | ⟨i, hi, hb, g, h135, h136, hA⟩
  · exact .done _ (.inl h1)
  · exact srch_from hp he hl hbcmp hdk hS H hW c.n i g st (by omega) hi hb h135 h136 hA

#guard_axioms srch

end

end ProverX64V3Clmul.Execute.ExecOnce
