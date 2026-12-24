module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Loop
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.WalksR
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Arith

/-!
# `drift::sort`: from `c1` to the loop

`c1_step`: the division of `len + 2^62 - 1` by `len` (`merge_tree_scale_factor`). The dividend is
at least `2^62`, so the code takes `divq` (directive 20); `divl`'s path is refuted. Before the walk
the cut's ghosts 21 and 22 are set to the quotient and the remainder (`At2.update`); the walk goes on
from the state `step_div` leaves to `hd` with an empty stack, the scan at `0` and the good run's
length (`mgBig` from `4097` words, else `mgSmall`) between `1` and the scratch's length (`mgBig_val`,
`mgSmall_val`). The empty slice's path to the push is refuted by `0 < len`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64.Absorb (div64_apply shr_or_eq_zero ofNat_ne shr_apply_toNat)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ProverAsm.Model.Sort.Drift (add_ofNat mgBigOf mgSmallOf mgBig_val mgSmall_val)
open ScratchSort (Hv)

set_option Elab.async false

@[expose] public section

theorem frameCut_hd : FrameCut hd := ⟨rfl, fun q hq => by simpa [hd, mcut] using hq⟩

/-! ## The division and the walk to `hd` -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- `merge_tree_scale_factor`'s dividend, `len + 2^62 - 1`. -/
abbrev scaleN (n : Nat) : Nat := n + 4611686018427387903

/-- **From `c1` to `hd`**: the division, then the loop's first run, the stack empty. -/
theorem c1_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPre rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) c1 (Pq rt σ S m0 c1 (P1 m0 xs c)) g st) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 816 (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 sizes xs eager c)) g st) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, hn, -, -, -, hk, -, -, -, -, -, hend, h0⟩ := id hpre
  obtain ⟨-, -, -, -, hclo, hv⟩ := hA.p
  have hn61 : xs.length < 2 ^ 61 := by omega
  have hsc : scaleN xs.length < 2 ^ 64 := by unfold scaleN; omega
  have e4 : g 4 = BitVec.ofNat 64 xs.length := by
    rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]
    apply BitVec.eq_of_toNat_eq
    rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hQ : ∀ {g : Nat → BitVec 64} {j : Nat} {x : BitVec 64}, 21 ≤ j → P1 m0 xs c g st.data →
      P1 m0 xs c (setG g j x) st.data := fun hj h => ⟨h.1.setG hj, h.2⟩
  have hA1 := At2.update (At2.update hA (j := 21) (x := BitVec.ofNat 64 (scaleN xs.length / xs.length))
    (by decide) (by decide) c1_free.1 (fun _ => Iff.rfl) (pq_setG (by decide) (hQ (by decide)) hA.p))
    (j := 22) (x := BitVec.ofNat 64 (scaleN xs.length % xs.length)) (by decide) (by decide) c1_free.2
    (fun _ => Iff.rfl)
    (pq_setG (by decide) (hQ (by decide)) (pq_setG (by decide) (hQ (by decide)) hA.p))
  generalize hg1 : setG (setG g 21 (BitVec.ofNat 64 (scaleN xs.length / xs.length))) 22
    (BitVec.ofNat 64 (scaleN xs.length % xs.length)) = g1 at hA1
  have e : ∀ j, j ≠ 21 → j ≠ 22 → g1 j = g j := fun j h21 h22 => by
    rw [← hg1, setG_ne h22, setG_ne h21]
  have e21 : g1 21 = BitVec.ofNat 64 (scaleN xs.length / xs.length) := by
    rw [← hg1, setG_ne (by decide), setG_eq]
  have e22 : g1 22 = BitVec.ofNat 64 (scaleN xs.length % xs.length) := by rw [← hg1, setG_eq]
  have e4' : g1 4 = BitVec.ofNat 64 xs.length := (e 4 (by decide) (by decide)).trans e4
  have hclo1 : Clo m0 c g1 := by rw [← hg1]; exact (hclo.setG (by decide)).setG (by decide)
  -- The edge to `hd`, the good run's length `mg`.
  have hnext : ∀ {Sy : SState} {s : MachineState} (mg : Sym), Match (c1.envAt k g1 st.data) Sy s.data →
      s.pc = Host.addrOf (k + hd.i) → edgeOkF 18 (σHd0 mg) c1 hd 4 Sy (writable c1) = true →
      MgOk m0 (gOf (σHd0 mg) (c1.envAt k g1 st.data)) →
      At2 k m0 816 (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 sizes xs eager c))
        (gOf (σHd0 mg) (c1.envAt k g1 st.data)) s := by
    intro Sy s mg hm hpc hok hmg
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
    have e17 : g1 17 = rspOf m0 - BitVec.ofNat 64 816 := ScratchSort.base17 hA1
    have hclo' : Clo m0 c (gOf (σHd0 mg) (c1.envAt k g1 st.data)) := hclo1
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := hd) (g := gOf (σHd0 mg) (c1.envAt k g1 st.data)) rfl
      (by decide) rfl e17 hclo'
    have hk' := ScratchSort.keeps_leaf hb hS hA1 frameCut_c1 (fun r hr => by cases hr) hm hww
    have hv' := ScratchSort.v_leaf hb hS hA1 frameCut_c1 rfl hm hww rfl hv
    refine ScratchSort.next_at hb hS hA1 frameCut_c1 frameCut_hd (by decide) hm hpc hok hreg hba
      (clos_al hpre rfl hclo' hk' (hA1.fixed.regs .r9)) (fun q hq => by cases hq)
      ⟨hclo', hmg, [], xs, [], [], ⟨by rw [List.nil_append]; exact hv', List.Perm.refl _, ?_, rfl,
        stackAt_nil _ _, depthsOk_nil⟩, rfl, ?_, h0, rfl⟩
    · show RunsAt sizes (reg m0 .rcx).toNat eager [1] []
      exact runsAt_one.mpr ⟨rfl, fun _ => List.Pairwise.nil, fun h => absurd h (by decide)⟩
    · show (g1 4).toNat = xs.length
      rw [e4', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hE4 : (c1.envAt k g1 st.data).vars 4 = BitVec.ofNat 64 xs.length := e4'
  refine At2.walk hp hA1 (cuts := cuts) (jt := jumpTable code) wC1 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => absurd hc.1 ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `divl`: the dividend is at least `2^62`
    show ¬(CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      (BinOp.apply .add .W64 (g1 4) (BitVec.ofNat 64 4611686018427387903)) (g1 4)) (BitVec.ofNat 64 32))
      (BitVec.ofNat 64 0) = true)
    rw [e4', add_ofNat, shr_or_eq_zero (by omega) (by omega)]
    simp only [decide_eq_true_eq, not_and, Nat.not_lt]
    omega
  -- `divq`
  obtain ⟨d, pc⟩ := s
  change pc = Host.addrOf (k + 20) at hpc
  subst hpc
  obtain ⟨r1, r2, r3⟩ := wC1_div
  have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (scaleN xs.length) := by
    rw [hm.regs .rax _ r1]
    show BinOp.apply .add .W64 (g1 4) (BitVec.ofNat 64 4611686018427387903) = _
    rw [e4', add_ofNat]
  have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ r2
  have hrsi : d.regs.get64 .rsi = BitVec.ofNat 64 xs.length := (hm.regs .rsi _ r3).trans e4'
  obtain ⟨hq, hr⟩ := div64_apply (scaleN xs.length) xs.length hsc (by omega)
  refine Eventually.bind (step_div (Or.inr rfl) (r := .rsi) (i := 21) (j := 22) (placed_infix hp code20) hm
    (by rw [hrdx]; rfl) (by rw [hrsi]; exact ofNat_ne (by omega) h0)
    (by show g1 21 = _; rw [hrax, hrsi, hq]; exact e21) (by show g1 22 = _; rw [hrax, hrsi, hr]; exact e22))
    fun s' ⟨hps, hms⟩ => ?_
  have hempty : ∀ {b : Bool}, (CmpOp.apply .ult .W64 (g1 4) (BitVec.ofNat 64 0) ||
      CmpOp.apply .eq .W64 (g1 4) (BitVec.ofNat 64 0)) = b → b = false := fun h => by
    rw [← h, e4', ult_toNat, eq_toNat]
    simp only [BitVec.toNat_ofNat, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  refine walk_then hp wD64 hA1.wf ⟨trivial, trivial, trivial, trivial, trivial⟩ (by rw [hps]) hms
    ⟨fun _ ⟨_, hc', _⟩ => absurd (hempty hc'.1) (by decide),
      fun s'' ⟨hm', hc', hpc'⟩ => .done _ ⟨_, hnext mgBig hm' hpc' okD64Hd ?_⟩,
      fun _ ⟨_, hc', _⟩ => absurd (hempty hc'.1) (by decide),
      fun s'' ⟨hm', hc', hpc'⟩ => .done _ ⟨_, hnext mgSmall hm' hpc' okD64Hd2 ?_⟩, trivial⟩
  · have hbig : (!(CmpOp.apply .ult .W64 (g1 4) (BitVec.ofNat 64 4097))) = true := hc'.2.1
    rw [e4', ult_toNat] at hbig
    simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at hbig
    obtain ⟨h1, h2⟩ := mgBig_val (n := .var 4) (fb := lgFb) hE4 (by omega) (by omega)
    show 1 ≤ ((mgBigOf (.var 4) lgFb).eval _).toNat ∧ ((mgBigOf (.var 4) lgFb).eval _).toNat ≤ _
    exact ⟨h1, by omega⟩
  · have h := mgSmall_val (n := .var 4) hE4 (by omega)
    show 1 ≤ ((mgSmallOf (.var 4)).eval _).toNat ∧ ((mgSmallOf (.var 4)).eval _).toNat ≤ _
    rw [h]
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
