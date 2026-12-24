module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.WalksR
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Arith

/-!
# `drift::sort`: from the entry to the loop

`entry_step`: the division of `len + 2^62 - 1` by `len` (`merge_tree_scale_factor`). The dividend is
at least `2^62`, so the code takes `divq` (directive 20); `divl`'s path is refuted. Before the walk the
entry's ghosts 21 and 22 are set to the quotient and the remainder (`At2.update`); the walk goes on
from the state `step_div` leaves to `hd` with an empty stack, the scan at `0` and the good run's length
(`mgBigOf` from `4097` entries, else `mgSmallOf`) between `1` and the scratch's length. The empty
slice's paths to the push are refuted by `0 < len`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort ProverAsm.Model.Sort.Drift
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64.Absorb (div64_apply shr_or_eq_zero ofNat_ne)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat sub_toNat)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

theorem frameCut_hd : FrameCut hd := ⟨rfl, fun q hq => by simpa [hd, mcut] using hq⟩

/-- `merge_tree_scale_factor`'s dividend, `len + 2^62 - 1`. -/
abbrev scaleN (n : Nat) : Nat := n + 4611686018427387903

/-- The 64-bit division: `divq %rsi`. -/
theorem code20 : ProverX64V3Clmul.Isa.FieldKClosure03.code[20]? = some (divDir .W64 .rsi) := by decide +kernel

section
variable [Kraken.Labels]

/-- **A cut's facts with a ghost set** that the cut's regions do not use, its own facts kept. -/
theorem pq_setG {rt : Runtime} {σ : RtState} {S : Nat} {m0 : MachineData} {B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    {x : BitVec 64} (hrs : ∀ p ∈ B.rs, p.1 ≠ j) (hQ : Q g d → Q (setG g j x) d)
    (h : Pq rt σ S m0 B Q g d) : Pq rt σ S m0 B Q (setG g j x) d := by
  obtain ⟨h1, h2, h0, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h0, fun r b n hr => h3 r b n (by rwa [regions_setG hrs] at hr),
    fun r r2 b b2 n n2 hne hr hr2 hb hb2 => h4 r r2 b b2 n n2 hne hr hr2 (by rwa [regions_setG hrs] at hb)
      (by rwa [regions_setG hrs] at hb2), hQ h5⟩

omit [Kraken.Labels] in
/-- The dividend as the code computes it. -/
theorem dividend_eval {E : Env} {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n ≤ 2 ^ 14) :
    BinOp.apply .sub .W64 (BinOp.apply .add .W64 (E.vars 4) (BitVec.ofNat 64 4611686018427387904))
      (BitVec.ofNat 64 1) = BitVec.ofNat 64 (scaleN n) := by
  rw [h4, add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [sub_toNat (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat, scaleN]
  omega

end

/-- The regions of a cut with the frame and the GOT slot only. -/
theorem rs0_regsOk [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Ent} {m0 : MachineData}
    (hb : Base rt S σ xs [] m0) {B : Cut2} {g : Nat → BitVec 64} (hrs : B.rs = rs0) (hro : B.ro = [1])
    (hbn : B.born = []) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 F) (e18 : g 18 = gotAddr "memcpy") :
    RegsOk F σ S m0 B g ∧ BornApart B g := by
  refine ⟨fun r b n hbr => ?_, fun r _ _ _ _ _ _ hr => by rw [hbn] at hr; cases hr⟩
  rw [Cut.regions_get, hrs] at hbr
  match r, hbr with
  | 0, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e17]; exact Kit.frame_regionOk (by rw [hro]; decide) (by rw [hbn]; decide)
  | 1, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e18]; exact Kit.got_ok hb (by rw [hro]; decide) (by rw [hbn]; decide)
  | r + 2, hbr => cases hbr

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From the entry to `hd`**: the division, then the loop's first run, the stack empty. -/
theorem entry_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 F (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 xs eager)) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hb := pre_base hpre
  obtain ⟨-, -, hv, hn, h0, h14, -, hk, -, -, -, -⟩ := id hpre
  have hA := Kit.entry_at (k := k) (F := F) hb hS
  have hsc : scaleN xs.length < 2 ^ 64 := by unfold scaleN; omega
  have e4 : Kit.g0 F m0 4 = BitVec.ofNat 64 xs.length := by
    rw [show Kit.g0 F m0 4 = reg m0 .rsi from Kit.g0_reg (F := F) .rsi]
    apply BitVec.eq_of_toNat_eq
    rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hQ : ∀ {g : Nat → BitVec 64} {j : Nat} {x : BitVec 64}, 21 ≤ j → g 18 = gotAddr "memcpy" →
      setG g j x 18 = gotAddr "memcpy" := fun hj h => (setG_ne (by omega)).trans h
  have hA1 := At2.update (At2.update hA (j := 21) (x := BitVec.ofNat 64 (scaleN xs.length / xs.length))
    (by decide) (by decide) entry_free.1 (fun _ => Iff.rfl) (pq_setG (by decide) (hQ (by decide)) hA.p))
    (j := 22) (x := BitVec.ofNat 64 (scaleN xs.length % xs.length)) (by decide) (by decide) entry_free.2
    (fun _ => Iff.rfl)
    (pq_setG (by decide) (hQ (by decide)) (pq_setG (by decide) (hQ (by decide)) hA.p))
  generalize hg1 : setG (setG (Kit.g0 F m0) 21 (BitVec.ofNat 64 (scaleN xs.length / xs.length))) 22
    (BitVec.ofNat 64 (scaleN xs.length % xs.length)) = g1 at hA1
  have e : ∀ j, j ≠ 21 → j ≠ 22 → g1 j = Kit.g0 F m0 j := fun j h21 h22 => by
    rw [← hg1, setG_ne h22, setG_ne h21]
  have e21 : g1 21 = BitVec.ofNat 64 (scaleN xs.length / xs.length) := by
    rw [← hg1, setG_ne (by decide), setG_eq]
  have e22 : g1 22 = BitVec.ofNat 64 (scaleN xs.length % xs.length) := by rw [← hg1, setG_eq]
  have e4' : g1 4 = BitVec.ofNat 64 xs.length := (e 4 (by decide) (by decide)).trans e4
  have e17 : g1 17 = rspOf m0 - BitVec.ofNat 64 F := Kit.base17 hA1
  have e18 : g1 18 = gotAddr "memcpy" := hA1.p.2.2.2.2.2
  let E := entry.envAt k g1 m0
  have hE4 : E.vars 4 = BitVec.ofNat 64 xs.length := e4'
  -- The edge to `hd`, the good run's length `mg`.
  have hnext : ∀ {Sy : SState} {s : MachineState} (mg : Sym), Match E Sy s.data →
      s.pc = Host.addrOf (k + hd.i) → edgeOkF 18 (σHd0 mg) entry hd 2 Sy (writable entry) = true →
      MgOk m0 (gOf (σHd0 mg) E) →
      At2 k m0 F (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 xs eager)) (gOf (σHd0 mg) E) s := by
    intro Sy s mg hm hpc hok hmg
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF hok
    obtain ⟨hreg, hba⟩ := rs0_regsOk hb (B := hd) (g := gOf (σHd0 mg) E) rfl rfl rfl e17 e18
    have hv' := Kit.v_leaf hb hS hA1 ⟨rfl, fun q hq => by simp [Cut2.entryGot, Cut2.entry] at hq⟩
      rfl hm hww rfl hv
    refine Kit.next_at hb hS hA1 ⟨rfl, fun q hq => by simp [Cut2.entryGot, Cut2.entry] at hq⟩
      frameCut_hd (by decide) hm hpc hok hreg hba (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨hmg, [], xs, [], [], ⟨by rw [List.nil_append]; exact hv', List.Perm.refl _,
        runsAt_one.mpr (runOk_sorted (k := (reg m0 .rcx).toNat) (eager := eager) []), rfl,
        stackAt_nil _ _, depthsOk_nil⟩, rfl, ?_, h0, rfl⟩
    show (g1 4).toNat = xs.length
    rw [e4', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA1 (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => absurd hc.1 ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `divl`: the dividend is at least `2^62`
    show ¬(CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (E.vars 4) (BitVec.ofNat 64 4611686018427387904))
        (BitVec.ofNat 64 1)) (E.vars 4)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true)
    rw [dividend_eval hE4 (by omega), hE4, shr_or_eq_zero hsc (by omega)]
    simp only [decide_eq_true_eq, not_and, Nat.not_lt]
    unfold scaleN
    omega
  -- `divq`
  obtain ⟨d, pc⟩ := s
  change pc = Host.addrOf (k + 20) at hpc
  subst hpc
  obtain ⟨r1, r2, r3⟩ := wE_div
  have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (scaleN xs.length) := by
    rw [hm.regs .rax _ r1]
    exact dividend_eval hE4 (by omega)
  have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ r2
  have hrsi : d.regs.get64 .rsi = BitVec.ofNat 64 xs.length := (hm.regs .rsi _ r3).trans hE4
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
      fun s'' ⟨hm', hc', hpc'⟩ => .done _ ⟨_, hnext _ hm' hpc' okD64Hd ?_⟩,
      fun _ ⟨_, hc', _⟩ => absurd (hempty hc'.1) (by decide),
      fun s'' ⟨hm', hc', hpc'⟩ => .done _ ⟨_, hnext _ hm' hpc' okD64Hd2 ?_⟩, trivial⟩
  · have hbig : (!(CmpOp.apply .ult .W64 (g1 4) (BitVec.ofNat 64 4097))) = true := hc'.2.1
    rw [e4', ult_toNat] at hbig
    simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at hbig
    obtain ⟨h1, h2⟩ := mgBig_val (fb := fbE) (E := E) (n := .var 4) hE4 (by omega) (by omega)
    show 1 ≤ ((mgBigOf (.var 4) fbE).eval E).toNat ∧ ((mgBigOf (.var 4) fbE).eval E).toNat ≤ _
    exact ⟨h1, by omega⟩
  · have h := mgSmall_val (E := E) (n := .var 4) hE4 (by omega)
    show 1 ≤ ((mgSmallOf (.var 4)).eval E).toNat ∧ ((mgSmallOf (.var 4)).eval E).toNat ≤ _
    rw [h]
    omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
