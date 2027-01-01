module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathFwd.Next
import all ProverAsm.Runtime.X64.Topology.PathFwd.NextWalks

/-!
# `<Components as Iterator>::next`: the second loop

The same steps as `Next`'s for the other compiled copy, `B`, which keeps `back` (`2`) in R8.
-/

namespace ProverAsm.Runtime.Topo.PathNext

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG
open ProverAsm.Runtime.Topo.PathFwd
open ProverX64V3Clmul.Runtime.PathNext (code jumpTargets)

@[expose] public section

/-- `Loc` with `back` in R8, `front` at `2`. -/
structure LocB (S : Nat) (p : BitVec 64) (n : Nat) (m0 m : MachineData) (s : Nat) : Prop extends
    Loc S p n m0 m 2 s where
  r8 : reg m .r8 = BitVec.ofNat 64 2

end

public section

section
variable {S : Nat} {p : BitVec 64} {n s : Nat} {m0 m m1 : MachineData} [Kraken.Labels]
  {Rs : List (BitVec 64 × Nat)} {E : Env} {L : SState}

/-- The body's registers in a walk's environment. -/
theorem LocB.body_ok (hL : LocB S p n m0 m s) (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval E) bodyB :=
  allOf_append (PathNext.body_ok hL.toLoc hE) ⟨hL.r8, trivial⟩

/-- **A leaf that leaves the `Components`.** -/
theorem LocB.keep (hL : LocB S p n m0 m s) (hE : EnvOf E m (regsOf 32 m0 (Os m0) Rs)) (hm : Match E L m1)
    (hI : In S 32 (NextG m0) rs kp m0 m1) (hc : keepChk L = true) (h8 : L.reg .r8 = some (.lit 2)) :
    LocB S p n m0 m1 s :=
  ⟨hL.toLoc.keep hE hm hI hc, hm.regs _ _ h8⟩

end

section
variable [Host] {S k : Nat} {p : BitVec 64} {n f0 h0 : Nat} {m0 : MachineData} {s i e t f : Nat} {st : MachineState}

/-! ## The scan -/

/-- **`B`'s scan**, from the piece's byte `i`. -/
theorem scanB (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (c : Nat) :
    ∀ i st, (n - s) - i ≤ c → i < n - s → st.pc = Host.addrOf (k + 119) → LocB S p n m0 st.data s →
      reg st.data .rax = p + BitVec.ofNat 64 s → (reg st.data .rdx).toNat = i → (reg st.data .r9).toNat = n - s →
      (∀ st' i e, LocB S p n m0 st'.data s → Pc rB p n m0 st'.data s i e → (reg st'.data .rcx).toNat % 2 ^ 8 = 255 →
        (reg st'.data .r11).toNat % 2 ^ 8 = 1 →
        (i ≠ 0 ∧ st'.pc = Host.addrOf (k + 150) ∨ i = 0 ∧ st'.pc = Host.addrOf (k + 170)) →
        Eventually (step1 Host.exe) (Goal S p n m0) st') →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  induction c with
  | zero => intro i st h1 h2; omega
  | succ c ih =>
    intro i st hc hi hpc hL h9 h8 hdx cont
    have hle := hL.le
    refine nwalk hp h hL.in_ (win_one (s := s) (j := i) (w := 1) (by decide) (by omega)) w119 0 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc (fun _ hE ↦ hL.body_ok hE) (fun _ hE ↦ ⟨alias_at hE (r := 3) rfl
        (ptr_add (x := i) ((hE.regv .rax).trans h9) ((congrArg BitVec.toNat (hE.regv .rdx)).trans h8)), trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) ?_
    have v8 : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .rdx).eval E).toNat = i := fun hE ↦
      (congrArg BitVec.toNat (hE.regv .rdx)).trans h8
    have vdx : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .r9).eval E).toNat = n - s := fun hE ↦
      (congrArg BitVec.toNat (hE.regv .r9)).trans hdx
    have v9 : ∀ {E : Env} {R}, EnvOf E st.data R → (Sym.reg .rax).eval E = p + BitVec.ofNat 64 s := fun hE ↦
      (hE.regv .rax).trans h9
    have hn := n_lt h
    have vi1 : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.bin .add .W64 (.reg .rdx) (.lit 1)).eval E).toNat = i + 1 :=
      fun hE ↦ add_val (v8 hE) (lit_toNat (by decide)) (by omega)
    have lo : ∀ {E : Env} {x : Sym} {b : Nat}, b < 2 ^ 8 →
        ((Sym.bin .merge .W8 x (.lit b)).eval E).toNat % 2 ^ 8 = b := fun hb ↦ lo_merge.trans (lit_lo hb)
    have b47 : ∀ {E : Env}, EnvOf E st.data (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (s + i), 1)]) →
        ((Sym.load 3 0 1).eval E).toNat % 2 ^ 8 = bts m0.dmem (p + BitVec.ofNat 64 s) i := fun hE ↦
      win_byte h hL.in_ hE (o := 0) (by omega)
    refine ⟨fun E st' hE hm hc hpc' hI ↦ ?_, fun E st' hE hm hc hpc' hI ↦ ?_, fun E st' hE hm hc hpc' hI ↦ ?_,
      fun E st' hE hm _ hpc' hI ↦ ?_, fun E st' hE hm hc hpc' hI ↦ ?_, trivial⟩
    · -- a `/` at once
      have c1 := of_decide_eq_true ((zero64 (v8 hE)).symm.trans hc.1)
      have c2 := of_decide_eq_true ((byte_eq (b47 hE) (by decide)).symm.trans hc.2.1)
      exact cont st' i 1 (hL.keep hE hm hI (by decide +kernel) rfl)
        ⟨(hm.regs .rax _ rfl).trans (v9 hE), (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (v8 hE),
          (congrArg BitVec.toNat (hm.regs .r10 _ rfl)).trans (lit_toNat (by decide)),
          (congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vdx hE), by omega, by omega, by decide, fun _ ↦ c2⟩
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r11 _ rfl)).trans (lo (by decide))) (.inr ⟨c1, hpc'⟩)
    · -- a `/` after `i` bytes
      have c1 := of_decide_eq_false ((zero64 (v8 hE)).symm.trans hc.1)
      have c2 := of_decide_eq_true ((byte_eq (b47 hE) (by decide)).symm.trans hc.2.1)
      exact cont st' i 1 (hL.keep hE hm hI (by decide +kernel) rfl)
        ⟨(hm.regs .rax _ rfl).trans (v9 hE), (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (v8 hE),
          (congrArg BitVec.toNat (hm.regs .r10 _ rfl)).trans (lit_toNat (by decide)),
          (congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vdx hE), by omega, by omega, by decide, fun _ ↦ c2⟩
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r11 _ rfl)).trans (lo (by decide))) (.inl ⟨c1, hpc'⟩)
    · -- the next byte
      have c1 := of_decide_eq_true ((ne_val (w64 (vdx hE)) (w64 (vi1 hE))).symm.trans hc.1)
      exact ih (i + 1) st' (by omega) (by omega) hpc' (hL.keep hE hm hI (by decide +kernel) rfl)
        ((hm.regs .rax _ rfl).trans (v9 hE)) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vi1 hE))
        ((congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vdx hE)) cont
    · -- the end of the path
      exact cont st' (n - s) 0 (hL.keep hE hm hI (by decide +kernel) rfl)
        ⟨(hm.regs .rax _ rfl).trans (v9 hE), (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vdx hE),
          (congrArg BitVec.toNat (hm.regs .r10 _ rfl)).trans (lit_toNat (by decide)),
          (congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vdx hE), Nat.le_refl _, by omega, by decide,
          fun h ↦ absurd h (by decide)⟩
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r11 _ rfl)).trans (lo (by decide))) (.inl ⟨by omega, hpc'⟩)
    · -- an empty path: no
      have c1 := of_decide_eq_true ((zero64 (vdx hE)).symm.trans (notf hc.1))
      omega

/-! ## The piece's class -/

/-- **`B`: the class of a piece that is not empty.** -/
theorem clsB (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hpc : st.pc = Host.addrOf (k + 150))
    (hL : LocB S p n m0 st.data s) (hP : Pc rB p n m0 st.data s i e) (hi0 : i ≠ 0)
    (hcx : (reg st.data .rcx).toNat % 2 ^ 8 = 255) (hf : (reg st.data .r11).toNat % 2 ^ 8 = 1)
    (cont : ∀ st' t f, LocB S p n m0 st'.data s → Pc rB p n m0 st'.data s i e →
      Cls m0.dmem (p + BitVec.ofNat 64 s) (i + e) t f → (reg st'.data .rcx).toNat % 2 ^ 8 = t →
      (reg st'.data .r11).toNat % 2 ^ 8 = f → st'.pc = Host.addrOf (k + 170) →
      Eventually (step1 Host.exe) (Goal S p n m0) st') : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hle := hP.le
  have hs := hL.le
  have v8 : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .rdx).eval E).toNat = i := fun hE ↦
    (congrArg BitVec.toNat (hE.regv .rdx)).trans hP.ri
  have lo : ∀ {E : Env} {x : Sym} {b : Nat}, b < 2 ^ 8 →
      ((Sym.bin .merge .W8 x (.lit b)).eval E).toNat % 2 ^ 8 = b := fun hb ↦ lo_merge.trans (lit_lo hb)
  have al : ∀ {w : Nat} {E : Env}, EnvOf E st.data (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (s + 0), w)]) →
      (Sym.reg .rax).eval E = E.base 3 + BitVec.ofInt 64 0 := fun hE ↦ by
    exact alias_at hE (r := 3) rfl ((hE.regv .rax).trans hP.ra)
  by_cases h1 : i = 1
  · subst h1
    refine nwalk hp h hL.in_ (win_one (s := s) (j := 0) (w := 1) (by decide) (by omega)) w150a 0 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ allOf_append (hL.body_ok hE) ⟨eq_ofNat hP.ri, trivial⟩) (fun _ hE ↦ ⟨al hE, trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) ⟨fun E st' hE hm hc hpc' hI ↦ ?_, fun E st' hE hm _ hpc' hI ↦ ?_, trivial⟩
    · -- `.`
      have b0 := of_decide_eq_true ((byte_eq (win_byte h hL.in_ hE (o := 0) (by omega)) (by decide)).symm.trans hc.1)
      exact cont st' 255 1 (hL.keep hE hm hI (by decide +kernel) rfl)
        (hP.keep (hE.keepR hm (q := .rax) rfl) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans
          (lit_toNat (by decide))) (hE.keepR hm (q := .r10) rfl) (hE.keepR hm (q := .r9) rfl))
        (.inl ⟨rfl, rfl, cls_one hP.e1 hP.sl b0⟩)
        ((congrArg (·.toNat % 2 ^ 8) (hE.keepR hm (q := .rcx) rfl)).trans hcx)
        ((congrArg (·.toNat % 2 ^ 8) (hE.keepR hm (q := .r11) rfl)).trans hf) hpc'
    · -- a name
      exact cont st' 9 0 (hL.keep hE hm hI (by decide +kernel) rfl)
        (hP.keep (hE.keepR hm (q := .rax) rfl) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans
          (lit_toNat (by decide))) (hE.keepR hm (q := .r10) rfl) (hE.keepR hm (q := .r9) rfl))
        (.inr (.inr ⟨rfl, rfl⟩)) ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r11 _ rfl)).trans (lit_lo (by decide))) hpc'
  by_cases h2 : i = 2
  · subst h2
    have nm : ∀ {E : Env} {st' : MachineState},
        EnvOf E st.data (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (s + 0), 2)]) → Match E w150b.S0 st'.data →
        In S 32 (NextG m0) rs kp m0 st'.data → st'.pc = Host.addrOf (k + 170) →
        Eventually (step1 Host.exe) (Goal S p n m0) st' := fun {_ st'} hE hm hI hpc' ↦
      cont st' 9 0 (hL.keep hE hm hI (by decide +kernel) rfl)
        (hP.keep (hE.keepR hm (q := .rax) rfl) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans
          (lit_toNat (by decide))) (hE.keepR hm (q := .r10) rfl) (hE.keepR hm (q := .r9) rfl))
        (.inr (.inr ⟨rfl, rfl⟩)) ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r11 _ rfl)).trans (lit_lo (by decide))) hpc'
    refine nwalk hp h hL.in_ (win_one (s := s) (j := 0) (w := 2) (by decide) (by omega)) w150b 0 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ allOf_append (hL.body_ok hE) ⟨eq_ofNat hP.ri, trivial⟩) (fun _ hE ↦ ⟨al hE, trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) ⟨fun _ _ hE hm _ hpc' hI ↦ nm hE hm hI hpc',
        fun _ _ hE hm _ hpc' hI ↦ nm hE hm hI hpc', fun E st' hE hm hc hpc' hI ↦ ?_, trivial⟩
    -- `..`
    have b1 := of_decide_eq_true ((byte_eq (win_byte h hL.in_ hE (o := 1) (by omega)) (by decide)).symm.trans
        (notf hc.1))
    have b0 := of_decide_eq_true
      ((byte_eq (win_byte h hL.in_ hE (o := 0) (by omega)) (by decide)).symm.trans (notf hc.2.1))
    exact cont st' 8 0 (hL.keep hE hm hI (by decide +kernel) rfl)
      (hP.keep (hE.keepR hm (q := .rax) rfl) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans
        (lit_toNat (by decide))) (hE.keepR hm (q := .r10) rfl) (hE.keepR hm (q := .r9) rfl))
      (.inr (.inl ⟨rfl, rfl, cls_two hP.e1 hP.sl b0 b1⟩))
      ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
      ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r11 _ rfl)).trans (lit_lo (by decide))) hpc'
  · -- a longer name
    refine nwalk hp h hL.in_ win_nil w150 0 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ hL.body_ok hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
      ⟨fun E st' hE _ hc _ _ ↦ ?_, fun E st' hE hm _ hpc' hI ↦ ?_, fun E st' hE _ hc _ _ ↦ ?_, trivial⟩
    · exact absurd (of_decide_eq_true ((eq_val (w64 (v8 hE)) (w64 (lit_toNat (by decide)))).symm.trans hc.1)) h2
    · exact cont st' 9 0 (hL.keep hE hm hI (by decide +kernel) rfl)
        (hP.keep (hE.keepR hm (q := .rax) rfl) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (v8 hE))
          (hE.keepR hm (q := .r10) rfl) (hE.keepR hm (q := .r9) rfl))
        (.inr (.inr ⟨rfl, rfl⟩)) ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r11 _ rfl)).trans (lit_lo (by decide))) hpc'
    · exact absurd (of_decide_eq_true ((eq_val (w64 (v8 hE)) (w64 (lit_toNat (by decide)))).symm.trans
        (notf hc.1))) h1

/-! ## The end of a piece -/

/-- **`B`: the piece off the path**, and the return or the loop's head. -/
theorem endB (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hpc : st.pc = Host.addrOf (k + 170))
    (hL : LocB S p n m0 st.data s) (hP : Pc rB p n m0 st.data s i e)
    (hC : Cls m0.dmem (p + BitVec.ofNat 64 s) (i + e) t f) (hcx : (reg st.data .rcx).toNat % 2 ^ 8 = t)
    (hf : (reg st.data .r11).toNat % 2 ^ 8 = f)
    (cont : ∀ st' s', s < s' → LocB S p n m0 st'.data s' → reg st'.data .rax = p + BitVec.ofNat 64 s' →
      (reg st'.data .r9).toNat = n - s' → st'.pc = Host.addrOf (k + 105) →
      Eventually (step1 Host.exe) (Goal S p n m0) st') : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hle := hP.le
  have hs := hL.le
  have hpos := hP.pos
  have hn := n_lt h
  have ht : t < 256 := by rcases hC with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have vk : ∀ {E : Env} {R}, EnvOf E st.data R →
      ((Sym.bin .add .W64 (.reg .rdx) (.reg .r10)).eval E).toNat = i + e := fun hE ↦
    add_val ((congrArg BitVec.toNat (hE.regv .rdx)).trans hP.ri) ((congrArg BitVec.toNat (hE.regv .r10)).trans hP.re)
      (by omega)
  have vn : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .r9).eval E).toNat = n - s := fun hE ↦
    (congrArg BitVec.toNat (hE.regv .r9)).trans hP.rn
  have vf : ∀ {E : Env} {R}, EnvOf E st.data R →
      ((Sym.bin .and .W8 (.reg .r11) (.reg .r11)).eval E).toNat % 2 ^ 8 = f := fun hE ↦
    lo_and.trans ((congrArg (·.toNat % 2 ^ 8) (hE.regv .r11)).trans hf)
  have va : ∀ {E : Env} {R}, EnvOf E st.data R → (Sym.reg .rax).eval E = p + BitVec.ofNat 64 s := fun hE ↦
    (hE.regv .rax).trans hP.ra
  have vp : ∀ {E : Env} {R}, EnvOf E st.data R →
      (Sym.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.reg .r10)) (.reg .rax)).eval E = p + BitVec.ofNat 64
        (s + (i + e)) :=
    fun hE ↦ ptr_add' (va hE) (vk hE)
  have vl : ∀ {E : Env} {R}, EnvOf E st.data R →
      ((Sym.bin .sub .W64 (.reg .r9) (.bin .add .W64 (.reg .rdx) (.reg .r10))).eval E).toNat = n - (s + (i + e)) :=
    fun hE ↦ (sub_val (vn hE) (vk hE) hle).trans (Nat.sub_sub _ _ _)
  refine nwalk hp h hL.in_ win_nil w170 228 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ hE ↦ hL.body_ok hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    ⟨fun E _ hE _ hc _ _ ↦ absurd (of_decide_eq_true ((ult_val (w64 (vn hE)) (w64 (vk hE))).symm.trans hc.1)) (Nat.not_lt.mpr hle), fun E st' hE hm hc hpc' hI ↦ ?_,
      fun E st' hE hm hc hpc' hI ↦ ?_, trivial⟩
  · -- skipped
    have hf1 := of_decide_eq_false ((byte_eq (vf hE) (by decide)).symm.trans (nott hc.1))
    have hJ : Junk m0.dmem (p + BitVec.ofNat 64 s) (i + e) := by
      rcases hC with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
      · exact h
      · exact h
      · exact absurd h hf1
    refine cont st' (s + (i + e)) (by omega) ⟨.at_ hE hm hI (by decide +kernel)
      (put0 hm (hE.at_ (r := 2) rfl) (by decide) (x := .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.reg .r10))
        (.reg .rax))
        (by decide +kernel) (congrArg BitVec.toNat (vp hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 8) (by decide)
        (x := .bin .sub .W64 (.reg .r9) (.bin .add .W64 (.reg .rdx) (.reg .r10))) (by decide +kernel) (vl hE)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_eq hn (by decide))))
      (leaf_word hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (by decide +kernel) (by rw [hE.mem]; exact hL.front))
      (by omega) fun ho ↦ ?_, hm.regs .r8 (.lit 2) rfl⟩ ((hm.regs .rax _ rfl).trans (vp hE))
      ((congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vl hE)) hpc'
    have := ord_drop (hL.ord ho) hJ
    rwa [addr_add, Nat.sub_sub] at this
  · -- a component
    have hf0 := of_decide_eq_true ((byte_eq (vf hE) (by decide)).symm.trans (notf hc.1))
    subst hf0
    refine ret hL.in_ hE hm hI (by decide +kernel) hpc' (res_piece hL.ord hC hle hs hpos hP.e1 hP.sl
      (put0 hm (hE.at_ (r := 1) rfl) (by decide) (x := .un .trunc .W8 (.reg .rcx)) (by decide +kernel)
        (trunc_lo.trans ((congrArg (·.toNat % 2 ^ 8) (hE.regv .rcx)).trans hcx)) (by simpa using ht))
      (put hm (hE.at_ (r := 1) rfl) (o := 8) (by decide) (x := .reg .rax) (by decide +kernel)
        (congrArg BitVec.toNat (va hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 1) rfl) (o := 16) (by decide) (x := .reg .rdx) (by decide +kernel)
        ((congrArg BitVec.toNat (hE.regv .rdx)).trans hP.ri) (Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt (by omega) hn)
          (by decide)))
      (put0 hm (hE.at_ (r := 2) rfl) (by decide) (x := .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.reg .r10))
        (.reg .rax))
        (by decide +kernel) (congrArg BitVec.toNat (vp hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 8) (by decide)
        (x := .bin .sub .W64 (.reg .r9) (.bin .add .W64 (.reg .rdx) (.reg .r10))) (by decide +kernel) (vl hE)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_eq hn (by decide))))
      (leaf_word hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (by decide +kernel) (by rw [hE.mem]; exact hL.front)))

/-! ## The loop -/

/-- **A piece of `B`**, from its first byte to the loop's head or the return. -/
theorem pieceB (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hpos : 0 < n - s)
    (hpc : st.pc = Host.addrOf (k + 119))
    (hL : LocB S p n m0 st.data s) (hax : reg st.data .rax = p + BitVec.ofNat 64 s) (hi : (reg st.data .rdx).toNat = 0)
    (hn : (reg st.data .r9).toNat = n - s)
    (cont : ∀ s' st', s < s' → st'.pc = Host.addrOf (k + 105) → LocB S p n m0 st'.data s' →
      reg st'.data .rax = p + BitVec.ofNat 64 s' → (reg st'.data .r9).toNat = n - s' →
      Eventually (step1 Host.exe) (Goal S p n m0) st') : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  refine scanB hp h (n - s) 0 st (by omega) hpos hpc hL hax hi hn fun st2 i e hL2 hP h1 h2 h3 ↦ ?_
  rcases h3 with ⟨hi, h3⟩ | ⟨rfl, h3⟩
  · exact clsB hp h h3 hL2 hP hi h1 h2 fun _ _ _ hL3 hP3 hC h4 h5 h6 ↦
      endB hp h h6 hL3 hP3 hC h4 h5 fun st4 s' h7 h8 h9 h10 h11 ↦ cont s' st4 h7 h11 h8 h9 h10
  · refine endB hp h h3 hL2 hP (.inl ⟨rfl, rfl, fun j hj ↦ ?_⟩) h1 h2 fun st4 s' h7 h8 h9 h10 h11 ↦
      cont s' st4 h7 h11 h8 h9 h10
    have he := hP.e1
    have hpos := hP.pos
    obtain rfl : j = 0 := by omega
    exact .inl (hP.sl (by omega))

/-- **`B`'s loop**, by the bytes left. -/
theorem loopB (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (c : Nat) :
    ∀ s st, n - s ≤ c → st.pc = Host.addrOf (k + 105) → LocB S p n m0 st.data s →
      reg st.data .rax = p + BitVec.ofNat 64 s → (reg st.data .r9).toNat = n - s →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro s st hc hpc hL hax hdx
  have hs := hL.le
  have vn : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .r9).eval E).toNat = n - s := fun hE ↦
    (congrArg BitVec.toNat (hE.regv .r9)).trans hdx
  refine nwalk hp h hL.in_ win_nil w105 219 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ hE ↦ hL.body_ok hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    ⟨fun _ _ _ _ hc' _ _ ↦ ?_, fun _ _ _ _ hc' _ _ ↦ absurd rfl (of_decide_eq_true ((ne_val (w := .W32) (x := 2) (y := 2)
        (by rw [zext_mod (lo_merge.trans (lit_lo (by decide)))]; decide) (by rw [lit_toNat (by decide)]; decide)).symm.trans hc'.1)),
      fun E st' hE hm hc' hpc' hI ↦ ?_, fun E st' hE hm hc' hpc' hI ↦ ?_, trivial⟩
  · -- `front` is `2`
    exact absurd (of_decide_eq_true ((byte_eq (lo_merge.trans (lit_lo (c := 2) (by decide))) (by decide)).symm.trans
      hc'.1)) (by decide)
  · -- nothing left
    have c1 := of_decide_eq_true ((zero64 (vn hE)).symm.trans hc'.1)
    refine ret hL.in_ hE hm hI (by decide +kernel) hpc' (.inl ⟨put0 hm (hE.at_ (r := 1) rfl) (by decide)
      (x := .un .trunc .W8 (.bin .merge .W8 (.reg .rcx) (.lit 255))) (by decide +kernel)
      (trunc_lo.trans (lo_merge.trans (lit_lo (by decide)))) (by decide), fun ho ↦ ?_⟩)
    have := hL.ord ho
    rw [c1] at this
    exact not_ord_zero this
  · have c1 := of_decide_eq_false ((zero64 (vn hE)).symm.trans hc'.1)
    exact pieceB hp h (Nat.pos_of_ne_zero c1) hpc' (hL.keep hE hm hI (by decide +kernel) rfl)
      ((hm.regs .rax _ rfl).trans ((hE.regv .rax).trans hax))
      ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (lit_toNat (by decide)))
      ((congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vn hE)) fun s' st2 _ h1 h2 h3 h4 ↦
        ih (n - s') (by have := h2.le; omega) s' st2 (Nat.le_refl _) h1 h2 h3 h4

end

end

end ProverAsm.Runtime.Topo.PathNext
