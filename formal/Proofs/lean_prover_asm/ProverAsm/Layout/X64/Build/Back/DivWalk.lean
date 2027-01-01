module

public import ProverAsm.Layout.X64.Build.T.Kit
public import ProverAsm.Commit.X64.Absorb.Div
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import Elf.X64.Sym.Div
import ProverAsm.Heavy

/-!
# A walk through a `div` (x86-64)

rustc divides with `divl` where dividend and divisor are below `2^32`, else with `divq`. `divWalk` checks both ways:
the
code to the `div`, then the
code after it, the quotient ghost `q` and the remainder ghost `q + 1`. `AtT.divWalk` is its soundness.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Layout.X64.Build.T
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The test of the `32`-bit way. -/
def smallS (ax dv : Sym) : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 ax dv) (.lit 32)) (.lit 0)

/-- A walk from `i`, by a `divl` at `i32` or a `divq` at `i64` of `ax` by `dv` in `r`, `nz` false before it, to leaves
that pass `chk`, which knows the way (true: `divl`). A stop needs `nz`. -/
def divWalk (A : Cut2) (cuts : List Nat) (lim : List (Nat × Nat × Nat)) (stp : Bool) (tgt : Nat → Option Tgt)
    (chk : Bool → Leaf → Bool)
    (q i i32 i64 : Nat)
    (r : Reg64) (ax dv : Sym) (nz : Option SBool) : Bool :=
  match run code jt cuts i A.S with
  | some lv => lv.all fun lf ↦ match lf.stop with
    | .at _ => match nz with | some c => lf.conds.contains (c, true) | none => false
    | .stuck j => lf.S.reg .rdx == some (.lit 0) && lf.S.reg r == some dv &&
        (match nz with | some c => lf.conds.contains (c, false) | none => true)
      &&
        walkT A cuts lim stp tgt (chk (j == i32)) (j + 1) (afterDiv q (q + 1) lf.S) &&
        ((j == i32 && lf.S.reg .rax == some (.un .trunc .W32 ax) && lf.conds.contains (smallS ax dv, true)) ||
          (j == i64 && !(j == i32) && lf.S.reg .rax == some ax))
    | _ => false
  | none => false

end

public section

section
variable [Host] {k : Nat} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}

theorem smallS_eval {E : Env} {ax dv : Sym} (h : (smallS ax dv).eval E = true) : (ax.eval E).toNat < 2 ^ 32 ∧
    (dv.eval E).toNat < 2 ^ 32 := by
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (ax.eval E) (dv.eval E))
      (BitVec.ofNat 64 32))
    (BitVec.ofNat 64 0) = true := h
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hs, beq_iff_eq] at h'
  have := congrArg BitVec.toNat h'
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      at this
  simp only [Nat.zero_mod] at this
  have h1 : (ax.eval E).toNat ≤ (ax.eval E).toNat ||| (dv.eval E).toNat := Nat.left_le_or
  have h2 : (dv.eval E).toNat ≤ (ax.eval E).toNat ||| (dv.eval E).toNat := Nat.right_le_or
  constructor <;> omega

/-- **A walk that `divWalk` accepts**: the divisor is not 0, so it does not stop. The caller sets the ghosts `q` and
`q
+ 1` to the quotient and the remainder. -/
theorem AtT.divWalkOf {cuts : List Nat} {i32 i64 : Nat} (hp : WalkFrom code k jt cuts A.i)
    (hp' : ∀ j, j = i32 ∨ j = i64 → WalkFrom code k jt cuts (j + 1)) (hA : AtT k m0 A P g st) {lim : List (Nat × Nat × Nat)}
    {stp : Bool}
    {tgt : Nat → Option Tgt}
    {chk : Bool → Leaf → Bool} {q : Nat} {r : Reg64} {ax dv : Sym} {nz : Option SBool} (hw : Back.divWalk A cuts
    lim stp tgt chk q A.i i32 i64
      r ax dv nz = true)
    (h32 : [divDir .W32 r].IsInfixAt Host.prog (k + i32)) (h64 : [divDir .W64 r].IsInfixAt Host.prog (k + i64)) {n w : Nat}
    (hax : ax.eval (A.envAt k g st.data) = BitVec.ofNat 64 n) (hdv : dv.eval (A.envAt k g st.data) = BitVec.ofNat 64 w)
    (hn : n < 2 ^ 64)
      (hw64 : w < 2 ^ 64)
    (hnz : ∀ c, nz = some c → c.eval (A.envAt k g st.data) = false) (hw0 : w ≠ 0) (hq : g q = BitVec.ofNat 64 (n / w))
      (hr : g (q + 1) = BitVec.ofNat 64 (n % w))
    {R : MachineState → Prop}
    (cont : ∀ s, (s = true → n < 2 ^ 32 ∧ w < 2 ^ 32) → ∀ lf, chk s lf = true → LeafIs A lim stp tgt lf →
    ∀ st', lf.Holds
      (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  unfold Back.divWalk at hw
  split at hw
  swap
  · cases hw
  rename_i lv hrun
  have hall := List.all_eq_true.1 hw
  refine hp hrun hA.wf (fun lf hl ↦ ?_) hA.pc hA.m fun lf hl st1 h1 ↦ ?_
  · have := hall lf hl
    revert this
    cases lf.stop <;> intro this <;> trivial
  · have := hall lf hl
    obtain ⟨hm, hcs, hpc⟩ := h1
    obtain ⟨d1, pc1⟩ := st1
    cases hs : lf.stop with
    | «at» s =>
      rw [hs] at this hpc
      cases hz : nz with
      | none => rw [hz] at this; cases this
      | some c =>
        rw [hz] at this
        have h1 := mem_of_allOf hcs (List.contains_iff_mem.1 this)
        rw [hnz c hz] at h1
        cases h1
    | stuck j =>
      rw [hs] at this hpc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at this
      obtain ⟨⟨⟨⟨hdx, hr0⟩, -⟩, hwk⟩, hx⟩ := this
      change pc1 = Host.addrOf (k + j) at hpc
      subst hpc
      have vd : d1.regs.get64 r = BitVec.ofNat 64 w := (hm.regs r _ hr0).trans hdv
      have fin : ((j == i32) = true → n < 2 ^ 32 ∧ w < 2 ^ 32) → ∀ s' : MachineState, s'.pc = Host.addrOf (k + j + 1) ∧
          Match (A.envAt k g st.data) (afterDiv q (q + 1) lf.S) s'.data → Eventually (step1 Host.exe) R s' :=
              fun hs s' ⟨hps, hms⟩ ↦
        hA.walkOf (hp' j (hx.imp (fun h ↦ h.1.1) fun h ↦ h.1.1)) hwk hps hms (cont _ hs)
      have ne : ∀ {b : BitVec 64}, b.toNat ≠ 0 → b ≠ 0 := fun h e ↦ h (by rw [e]; rfl)
      rcases hx with ⟨⟨hj, hax'⟩, hsm⟩ | ⟨⟨hj, hj2⟩, hax'⟩
      · obtain rfl := hj
        have hsm := smallS_eval (mem_of_allOf hcs (List.contains_iff_mem.1 hsm))
        rw [hax, hdv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hw64] at hsm
        have hd := ProverAsm.Commit.X64.Absorb.div32_apply n w hsm.1 hsm.2
        have va : d1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) :=
          (hm.regs .rax _ hax').trans (congrArg (UnOp.apply .trunc .W32) hax)
        refine Eventually.bind (step_div (Or.inl rfl) (r := r) (i := q) (j := q + 1) h32 hm (by
            rw [hm.regs .rdx _ hdx]; rfl)
          (by
            rw [vd]
            intro e
            have := congrArg BitVec.toNat e
            simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
            change _ = 0 at this
            omega)
          (by rw [va, vd]; exact hq.trans hd.1.symm) (by rw [va, vd]; exact hr.trans hd.2.symm)) (fin fun _ ↦ hsm)
      · obtain rfl := hj
        have hd := ProverAsm.Commit.X64.Absorb.div64_apply n w hn hw64
        have va : d1.regs.get64 .rax = BitVec.ofNat 64 n := (hm.regs .rax _ hax').trans hax
        refine Eventually.bind (step_div (Or.inr rfl) (r := r) (i := q) (j := q + 1) h64 hm (by
            rw [hm.regs .rdx _ hdx]; rfl)
          (by
            rw [vd]
            intro e
            have := congrArg BitVec.toNat e
            simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
            change _ = 0 at this
            omega)
          (by rw [va, vd]; exact hq.trans hd.1.symm) (by rw [va, vd]; exact hr.trans hd.2.symm)) (fin fun he ↦ by
              rw [he] at hj2; cases hj2)
    | _ => rw [hs] at this; cases this

/-- `AtT.divWalkOf` where the function is placed. -/
theorem AtT.divWalk (hp : Placed code k) (hA : AtT k m0 A P g st) {cuts : List Nat} {lim : List (Nat × Nat × Nat)}
    {stp : Bool}
    {tgt : Nat → Option Tgt}
    {chk : Bool → Leaf → Bool} {q i32 i64 : Nat} {r : Reg64} {ax dv : Sym} {nz : Option SBool} (hw : Back.divWalk A cuts
    lim stp tgt chk q A.i i32 i64
      r ax dv nz = true)
    (h32 : ProverX64V3Clmul.Prove.CpuProveExecution.code[i32]? = some (divDir .W32 r))
    (h64 : ProverX64V3Clmul.Prove.CpuProveExecution.code[i64]? =
      some (divDir .W64 r)) {n w : Nat}
    (hax : ax.eval (A.envAt k g st.data) = BitVec.ofNat 64 n) (hdv : dv.eval (A.envAt k g st.data) = BitVec.ofNat 64 w)
    (hn : n < 2 ^ 64)
      (hw64 : w < 2 ^ 64)
    (hnz : ∀ c, nz = some c → c.eval (A.envAt k g st.data) = false) (hw0 : w ≠ 0) (hq : g q = BitVec.ofNat 64 (n / w))
      (hr : g (q + 1) = BitVec.ofNat 64 (n % w))
    {R : MachineState → Prop}
    (cont : ∀ s, (s = true → n < 2 ^ 32 ∧ w < 2 ^ 32) → ∀ lf, chk s lf = true → LeafIs A lim stp tgt lf →
    ∀ st', lf.Holds
      (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  AtT.divWalkOf (hp.walkFrom _) (fun _ _ ↦ hp.walkFrom _) hA hw (placed_infix hp h32) (placed_infix hp h64) hax hdv hn hw64 hnz hw0 hq hr cont

/-- `AtT.divWalkOf` where the function is placed but for the directive `c`, to which the walk does not come. -/
theorem AtT.divWalkB {c : Nat} (hp : PlacedBut c code k) (hA : AtT k m0 A P g st) {cuts : List Nat} [F : FenceAt c code jt cuts] {lim : List (Nat × Nat × Nat)}
    {stp : Bool}
    {tgt : Nat → Option Tgt}
    {chk : Bool → Leaf → Bool} {q i32 i64 : Nat} {r : Reg64} {ax dv : Sym} {nz : Option SBool} (hw : Back.divWalk A cuts
    lim stp tgt chk q A.i i32 i64
      r ax dv nz = true)
    (h32 : ProverX64V3Clmul.Prove.CpuProveExecution.code[i32]? = some (divDir .W32 r))
    (h64 : ProverX64V3Clmul.Prove.CpuProveExecution.code[i64]? =
      some (divDir .W64 r)) {n w : Nat}
    (hax : ax.eval (A.envAt k g st.data) = BitVec.ofNat 64 n) (hdv : dv.eval (A.envAt k g st.data) = BitVec.ofNat 64 w)
    (hn : n < 2 ^ 64)
      (hw64 : w < 2 ^ 64)
    (hnz : ∀ c, nz = some c → c.eval (A.envAt k g st.data) = false) (hw0 : w ≠ 0) (hq : g q = BitVec.ofNat 64 (n / w))
      (hr : g (q + 1) = BitVec.ofNat 64 (n % w))
    {R : MachineState → Prop}
    (cont : ∀ s, (s = true → n < 2 ^ 32 ∧ w < 2 ^ 32) → ∀ lf, chk s lf = true → LeafIs A lim stp tgt lf →
    ∀ st', lf.Holds
      (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st')
    (h0 : A.i ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) (h1 : i32 + 1 ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl)
    (h2 : i64 + 1 ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) (n1 : i32 ≠ c := by decide) (n2 : i64 ≠ c := by decide) :
    Eventually (step1 Host.exe) R st :=
  AtT.divWalkOf (hp.walkFrom h0) (fun j hj ↦ hp.walkFrom (by rcases hj with rfl | rfl <;> assumption)) hA hw (hp.infix n1 h32) (hp.infix n2 h64) hax hdv hn hw64 hnz hw0 hq hr cont

omit [Host] in
/-- **An edge of a walk**, from a leaf at a directive that is no stop's call. -/
theorem _root_.ProverAsm.Layout.X64.Build.T.LeafIs.toEdge [Kraken.Labels] {lim : List (Nat × Nat × Nat)} {stp : Bool}
    {tgt : Nat → Option Tgt} {lf : Leaf} (h : LeafIs A lim stp tgt lf) {t : Tgt}
    (hs : lf.stop = .at t.e.B.i) (hn : stopSites.contains t.e.B.i = false) (ht : tgt t.e.B.i = some t) :
    edgeT A lim t lf.S = true := by
  rcases h with ⟨j, hj, hm, -, -⟩ | ⟨t', h', ht', hok⟩ | ⟨t', l, h', -⟩
  · rw [← Stop.at.inj (hj.symm.trans hs), List.contains_iff_mem.2 hm] at hn
    cases hn
  · rw [← Stop.at.inj (h'.symm.trans hs), ht'] at ht
    obtain rfl := Option.some.inj ht
    exact hok
  · rcases h' with h' | h' <;> rw [hs] at h' <;> cases h'

end

end

#guard_axioms AtT.divWalk

end ProverAsm.Layout.X64.Build.Back
