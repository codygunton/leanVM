module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathFwd.NextState
import all ProverAsm.Runtime.X64.Topology.PathFwd.NextWalks

/-!
# `<Components as Iterator>::next` meets its contract

Both compiled loops keep a piece of the path in five registers (`Roles`): the piece's address, its length `i`, `e`
(`1` if a `/` ends it), the path's length, and a flag that says to skip the piece. `Pc` says so; at the end of a piece
RCX has its tag (`Cls`). `A` and `B` differ in the registers and in the order of a few instructions, so each step is
proved for both.

- `scanA`, `scanB`: the scan for a `/`, by the bytes left to scan.
- `clsA`, `clsB`: the piece's tag, from its first two bytes when it has at most two.
- `endA`, `endB`: the piece off the path, and the return or the loop's head.
- `loopA`, `loopB`: the loop, by the bytes left: each round takes at least one.
- `start`: a path without a root, whose first `.` is a component.
-/

namespace ProverAsm.Runtime.Topo.PathNext

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG
open ProverAsm.Runtime.Topo.PathFwd
open ProverX64V3Clmul.Runtime.PathNext (code jumpTargets)

@[expose] public section

/-- The registers of a loop. -/
structure Roles where
  a : Reg64
  i : Reg64
  e : Reg64
  n : Reg64
  f : Reg64

/-- `A`'s registers. -/
def rA : Roles := ⟨.r9, .r8, .rax, .rdx, .r10⟩

/-- `B`'s registers. -/
def rB : Roles := ⟨.rax, .rdx, .r10, .r9, .r11⟩

/-- **A piece of the path** past its first `s` bytes: `i` bytes, and a `/` after them if `e` is `1`. -/
structure Pc (R : Roles) (p : BitVec 64) (n : Nat) (m0 m : MachineData) (s i e : Nat) : Prop where
  ra : reg m R.a = p + BitVec.ofNat 64 s
  ri : (reg m R.i).toNat = i
  re : (reg m R.e).toNat = e
  rn : (reg m R.n).toNat = n - s
  le : i + e ≤ n - s
  pos : 0 < i + e
  e1 : e ≤ 1
  sl : e = 1 → bts m0.dmem (p + BitVec.ofNat 64 s) i = 47

/-- **A piece's class**: skipped (`255`), `..` (`8`), or a name (`9`). A piece that is not a name has only `/` and
`.`. -/
def Cls (d : DataMem) (q : BitVec 64) (k t f : Nat) : Prop :=
  (t = 255 ∧ f = 1 ∧ Junk d q k) ∨ (t = 8 ∧ f = 0 ∧ Junk d q k) ∨ (t = 9 ∧ f = 0)

end

public section

section
variable {d d' : DataMem} {out c p : BitVec 64} {n s i e t : Nat}

/-- The result for a piece that is not skipped. -/
theorem res_piece (ho : PathOrd d p n → PathOrd d (p + BitVec.ofNat 64 s) (n - s))
    (hc : Cls d (p + BitVec.ofNat 64 s) (i + e) t 0) (hle : i + e ≤ n - s) (hs : s ≤ n) (hpos : 0 < i + e) (he : e ≤ 1)
    (hsl : e = 1 → bts d (p + BitVec.ofNat 64 s) i = 47) (h1 : WordAt d' out 1 t)
    (h2 : WordAt d' (out + 8#64) 8 (p + BitVec.ofNat 64 s).toNat) (h3 : WordAt d' (out + 16#64) 8 i)
    (h4 : WordAt d' c 8 (p + BitVec.ofNat 64 (s + (i + e))).toNat) (h5 : WordAt d' (c + 8#64) 8 (n - (s + (i + e))))
    (h6 : WordAt d' (c + 56#64) 1 2) : NextRes d d' out c p n := by
  have ht : t = 8 ∧ Junk d (p + BitVec.ofNat 64 s) (i + e) ∨ t = 9 := by
    rcases hc with ⟨-, h, -⟩ | ⟨h, -, h'⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact .inl ⟨h, h'⟩
    · exact .inr h
  refine .inr ⟨t, s + (i + e), by omega, by omega, h1, by omega, by omega, h4, h5, h6, fun h9 h ↦ ?_, fun _ ↦
    ⟨s, i, by omega, h2, h3, fun h ↦ ?_⟩⟩
  · obtain ⟨-, hj⟩ := ht.resolve_right h9
    have := ord_drop (ho h) hj
    rwa [addr_add, Nat.sub_sub] at this
  · have := ord_cut (ho h) he hsl
    rwa [addr_add, Nat.sub_sub] at this

end

section
variable [Host] {S k : Nat} {p : BitVec 64} {n f0 h0 : Nat} {m0 : MachineData} {s i e t f : Nat} {st : MachineState}

omit [Host] in
/-- A window at the `j`th byte of the path past its first `s`. -/
theorem win_one {j w : Nat} (hw : 0 < w) (hj : s + j + w ≤ n) : Win p n [(p + BitVec.ofNat 64 (s + j), w)] :=
  fun r hr ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨s + j, rfl, hw, by omega⟩

omit [Host] in
theorem win_nil : Win p n [] := fun _ h ↦ nomatch h

omit [Host] in
/-- A byte of a window, as the entry's. -/
theorem win_byte [Kraken.Labels] (h : NextPre S p n f0 h0 m0) {m : MachineData}
    (hI : In S 32 (NextG m0) rs kp m0 m) {j w o : Nat} {E : Env}
    (hE : EnvOf E m (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (s + j), w)])) (ho : s + j + o < n) :
    ((Sym.load 3 o 1).eval E).toNat % 2 ^ 8 = bts m0.dmem (p + BitVec.ofNat 64 s) (j + o) := by
  have hb := path_byte h hI (i := s + j + o) ho
  have hk : (m.dmem.get? (p + BitVec.ofNat 64 (s + j) + BitVec.ofNat 64 o)).isSome := by
    rw [addr_add, hb]
    exact h.path.1 _ ho
  rw [hE.byte (r := 3) rfl hk, Nat.mod_eq_of_lt (show bt _ _ < 2 ^ 8 from bt_lt _ _), bts_add]
  unfold bt bts bt
  rw [addr_add, hb, Nat.add_assoc]

/-! ## The scan -/

/-- **`A`'s scan**, from the piece's byte `i`. -/
theorem scanA (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (c : Nat) :
    ∀ i st, (n - s) - i ≤ c → i < n - s → st.pc = Host.addrOf (k + 44) → Loc S p n m0 st.data 2 s →
      reg st.data .r9 = p + BitVec.ofNat 64 s → (reg st.data .r8).toNat = i → (reg st.data .rdx).toNat = n - s →
      (∀ st' i e, Loc S p n m0 st'.data 2 s → Pc rA p n m0 st'.data s i e → (reg st'.data .rcx).toNat % 2 ^ 8 = 255 →
        (reg st'.data .r10).toNat % 2 ^ 8 = 1 →
        (i ≠ 0 ∧ st'.pc = Host.addrOf (k + 63) ∨ i = 0 ∧ st'.pc = Host.addrOf (k + 82)) →
        Eventually (step1 Host.exe) (Goal S p n m0) st') →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  induction c with
  | zero => intro i st h1 h2; omega
  | succ c ih =>
    intro i st hc hi hpc hL h9 h8 hdx cont
    have hle := hL.le
    refine nwalk hp h hL.in_ (win_one (s := s) (j := i) (w := 1) (by decide) (by omega)) w44 0 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc (fun _ hE ↦ body_ok hL hE) (fun _ hE ↦ ⟨alias_at hE (r := 3) rfl
        (ptr_add (x := i) ((hE.regv .r9).trans h9) ((congrArg BitVec.toNat (hE.regv .r8)).trans h8)), trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) ?_
    have v8 : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .r8).eval E).toNat = i := fun hE ↦
      (congrArg BitVec.toNat (hE.regv .r8)).trans h8
    have vdx : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .rdx).eval E).toNat = n - s := fun hE ↦
      (congrArg BitVec.toNat (hE.regv .rdx)).trans hdx
    have v9 : ∀ {E : Env} {R}, EnvOf E st.data R → (Sym.reg .r9).eval E = p + BitVec.ofNat 64 s := fun hE ↦
      (hE.regv .r9).trans h9
    have hn := n_lt h
    have vi1 : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.bin .add .W64 (.reg .r8) (.lit 1)).eval E).toNat = i + 1 :=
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
      exact cont st' i 1 (hL.keep hE hm hI (by decide +kernel))
        ⟨(hm.regs .r9 _ rfl).trans (v9 hE), (congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans (v8 hE),
          (congrArg BitVec.toNat (hm.regs .rax _ rfl)).trans (lit_toNat (by decide)),
          (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vdx hE), by omega, by omega, by decide, fun _ ↦ c2⟩
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r10 _ rfl)).trans (lo (by decide))) (.inr ⟨c1, hpc'⟩)
    · -- a `/` after `i` bytes
      have c1 := of_decide_eq_false ((zero64 (v8 hE)).symm.trans hc.1)
      have c2 := of_decide_eq_true ((byte_eq (b47 hE) (by decide)).symm.trans hc.2.1)
      exact cont st' i 1 (hL.keep hE hm hI (by decide +kernel))
        ⟨(hm.regs .r9 _ rfl).trans (v9 hE), (congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans (v8 hE),
          (congrArg BitVec.toNat (hm.regs .rax _ rfl)).trans (lit_toNat (by decide)),
          (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vdx hE), by omega, by omega, by decide, fun _ ↦ c2⟩
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r10 _ rfl)).trans (lo (by decide))) (.inl ⟨c1, hpc'⟩)
    · -- the next byte
      have c1 := of_decide_eq_true ((ne_val (w64 (vdx hE)) (w64 (vi1 hE))).symm.trans hc.1)
      exact ih (i + 1) st' (by omega) (by omega) hpc' (hL.keep hE hm hI (by decide +kernel))
        ((hm.regs .r9 _ rfl).trans (v9 hE)) ((congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans (vi1 hE))
        ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vdx hE)) cont
    · -- the end of the path
      exact cont st' (n - s) 0 (hL.keep hE hm hI (by decide +kernel))
        ⟨(hm.regs .r9 _ rfl).trans (v9 hE), (congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans (vdx hE),
          (congrArg BitVec.toNat (hm.regs .rax _ rfl)).trans (lit_toNat (by decide)),
          (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vdx hE), Nat.le_refl _, by omega, by decide,
          fun h ↦ absurd h (by decide)⟩
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r10 _ rfl)).trans (lo (by decide))) (.inl ⟨by omega, hpc'⟩)
    · -- an empty path: no
      have c1 := of_decide_eq_true ((zero64 (vdx hE)).symm.trans (notf hc.1))
      omega

/-! ## The piece's class -/

omit [Host] in
/-- The class of a piece of one byte. -/
theorem cls_one {d : DataMem} {q : BitVec 64} (he : e ≤ 1) (hsl : e = 1 → bts d q 1 = 47) (h0 : bts d q 0 = 46) :
    Junk d q (1 + e) := fun j hj ↦ by
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · exact .inr h0
  · exact .inl (hsl (by omega))

omit [Host] in
/-- The class of `..`. -/
theorem cls_two {d : DataMem} {q : BitVec 64} (he : e ≤ 1) (hsl : e = 1 → bts d q 2 = 47) (h0 : bts d q 0 = 46)
    (h1 : bts d q 1 = 46) : Junk d q (2 + e) := fun j hj ↦ by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · exact .inr h0
  · exact .inr h1
  · exact .inl (hsl (by omega))

omit [Host] in
/-- A piece's registers at a leaf that leaves them, but for the length's literal. -/
theorem Pc.keep [Kraken.Labels] {R : Roles} {m m1 : MachineData} (hP : Pc R p n m0 m s i e)
    (ha : reg m1 R.a = reg m R.a) (hi : (reg m1 R.i).toNat = i) (he : reg m1 R.e = reg m R.e)
    (hn : reg m1 R.n = reg m R.n) : Pc R p n m0 m1 s i e :=
  ⟨ha.trans hP.ra, hi, (congrArg BitVec.toNat he).trans hP.re, (congrArg BitVec.toNat hn).trans hP.rn, hP.le, hP.pos,
    hP.e1,
    hP.sl⟩

/-- **`A`: the class of a piece that is not empty.** -/
theorem clsA (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hpc : st.pc = Host.addrOf (k + 63))
    (hL : Loc S p n m0 st.data 2 s) (hP : Pc rA p n m0 st.data s i e) (hi0 : i ≠ 0)
    (hcx : (reg st.data .rcx).toNat % 2 ^ 8 = 255) (hf : (reg st.data .r10).toNat % 2 ^ 8 = 1)
    (cont : ∀ st' t f, Loc S p n m0 st'.data 2 s → Pc rA p n m0 st'.data s i e →
      Cls m0.dmem (p + BitVec.ofNat 64 s) (i + e) t f → (reg st'.data .rcx).toNat % 2 ^ 8 = t →
      (reg st'.data .r10).toNat % 2 ^ 8 = f → st'.pc = Host.addrOf (k + 82) →
      Eventually (step1 Host.exe) (Goal S p n m0) st') : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hle := hP.le
  have hs := hL.le
  have v8 : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .r8).eval E).toNat = i := fun hE ↦
    (congrArg BitVec.toNat (hE.regv .r8)).trans hP.ri
  have lo : ∀ {E : Env} {x : Sym} {b : Nat}, b < 2 ^ 8 →
      ((Sym.bin .merge .W8 x (.lit b)).eval E).toNat % 2 ^ 8 = b := fun hb ↦ lo_merge.trans (lit_lo hb)
  have al : ∀ {w : Nat} {E : Env}, EnvOf E st.data (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (s + 0), w)]) →
      (Sym.reg .r9).eval E = E.base 3 + BitVec.ofInt 64 0 := fun hE ↦ by
    exact alias_at hE (r := 3) rfl ((hE.regv .r9).trans hP.ra)
  by_cases h1 : i = 1
  · subst h1
    refine nwalk hp h hL.in_ (win_one (s := s) (j := 0) (w := 1) (by decide) (by omega)) w63a 0 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ allOf_append (body_ok hL hE) ⟨eq_ofNat hP.ri, trivial⟩) (fun _ hE ↦ ⟨al hE, trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) ⟨fun E st' hE hm hc hpc' hI ↦ ?_, fun E st' hE hm _ hpc' hI ↦ ?_, trivial⟩
    · -- `.`
      have b0 := of_decide_eq_true ((byte_eq (win_byte h hL.in_ hE (o := 0) (by omega)) (by decide)).symm.trans hc.1)
      exact cont st' 255 1 (hL.keep hE hm hI (by decide +kernel))
        (hP.keep (hE.keepR hm (q := .r9) rfl) ((congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans
          (lit_toNat (by decide))) (hE.keepR hm (q := .rax) rfl) (hE.keepR hm (q := .rdx) rfl))
        (.inl ⟨rfl, rfl, cls_one hP.e1 hP.sl b0⟩)
        ((congrArg (·.toNat % 2 ^ 8) (hE.keepR hm (q := .rcx) rfl)).trans hcx)
        ((congrArg (·.toNat % 2 ^ 8) (hE.keepR hm (q := .r10) rfl)).trans hf) hpc'
    · -- a name
      exact cont st' 9 0 (hL.keep hE hm hI (by decide +kernel))
        (hP.keep (hE.keepR hm (q := .r9) rfl) ((congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans
          (lit_toNat (by decide))) (hE.keepR hm (q := .rax) rfl) (hE.keepR hm (q := .rdx) rfl))
        (.inr (.inr ⟨rfl, rfl⟩)) ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r10 _ rfl)).trans (lit_lo (by decide))) hpc'
  by_cases h2 : i = 2
  · subst h2
    have nm : ∀ {E : Env} {st' : MachineState},
        EnvOf E st.data (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (s + 0), 2)]) → Match E w63b.S0 st'.data →
        In S 32 (NextG m0) rs kp m0 st'.data → st'.pc = Host.addrOf (k + 82) →
        Eventually (step1 Host.exe) (Goal S p n m0) st' := fun {_ st'} hE hm hI hpc' ↦
      cont st' 9 0 (hL.keep hE hm hI (by decide +kernel))
        (hP.keep (hE.keepR hm (q := .r9) rfl) ((congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans
          (lit_toNat (by decide))) (hE.keepR hm (q := .rax) rfl) (hE.keepR hm (q := .rdx) rfl))
        (.inr (.inr ⟨rfl, rfl⟩)) ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r10 _ rfl)).trans (lit_lo (by decide))) hpc'
    refine nwalk hp h hL.in_ (win_one (s := s) (j := 0) (w := 2) (by decide) (by omega)) w63b 0 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ allOf_append (body_ok hL hE) ⟨eq_ofNat hP.ri, trivial⟩) (fun _ hE ↦ ⟨al hE, trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) ⟨fun _ _ hE hm _ hpc' hI ↦ nm hE hm hI hpc',
        fun _ _ hE hm _ hpc' hI ↦ nm hE hm hI hpc', fun E st' hE hm hc hpc' hI ↦ ?_, trivial⟩
    -- `..`
    have b1 := of_decide_eq_true ((byte_eq (win_byte h hL.in_ hE (o := 1) (by omega)) (by decide)).symm.trans
        (notf hc.1))
    have b0 := of_decide_eq_true
      ((byte_eq (win_byte h hL.in_ hE (o := 0) (by omega)) (by decide)).symm.trans (notf hc.2.1))
    exact cont st' 8 0 (hL.keep hE hm hI (by decide +kernel))
      (hP.keep (hE.keepR hm (q := .r9) rfl) ((congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans
        (lit_toNat (by decide))) (hE.keepR hm (q := .rax) rfl) (hE.keepR hm (q := .rdx) rfl))
      (.inr (.inl ⟨rfl, rfl, cls_two hP.e1 hP.sl b0 b1⟩))
      ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
      ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r10 _ rfl)).trans (lit_lo (by decide))) hpc'
  · -- a longer name
    refine nwalk hp h hL.in_ win_nil w63 0 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ body_ok hL hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
      ⟨fun E st' hE _ hc _ _ ↦ ?_, fun E st' hE hm _ hpc' hI ↦ ?_, fun E st' hE _ hc _ _ ↦ ?_, trivial⟩
    · exact absurd (of_decide_eq_true ((eq_val (w64 (v8 hE)) (w64 (lit_toNat (by decide)))).symm.trans hc.1)) h1
    · exact cont st' 9 0 (hL.keep hE hm hI (by decide +kernel))
        (hP.keep (hE.keepR hm (q := .r9) rfl) ((congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans (v8 hE))
          (hE.keepR hm (q := .rax) rfl) (hE.keepR hm (q := .rdx) rfl))
        (.inr (.inr ⟨rfl, rfl⟩)) ((congrArg (·.toNat % 2 ^ 8) (hm.regs .rcx _ rfl)).trans (lo (by decide)))
        ((congrArg (·.toNat % 2 ^ 8) (hm.regs .r10 _ rfl)).trans (lit_lo (by decide))) hpc'
    · exact absurd (of_decide_eq_true ((eq_val (w64 (v8 hE)) (w64 (lit_toNat (by decide)))).symm.trans
        (notf hc.1))) h2

/-! ## The end of a piece -/

/-- **`A`: the piece off the path**, and the return or the loop's head. -/
theorem endA (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hpc : st.pc = Host.addrOf (k + 82))
    (hL : Loc S p n m0 st.data 2 s) (hP : Pc rA p n m0 st.data s i e)
    (hC : Cls m0.dmem (p + BitVec.ofNat 64 s) (i + e) t f) (hcx : (reg st.data .rcx).toNat % 2 ^ 8 = t)
    (hf : (reg st.data .r10).toNat % 2 ^ 8 = f)
    (cont : ∀ st' s', s < s' → Loc S p n m0 st'.data 2 s' → reg st'.data .rax = p + BitVec.ofNat 64 s' →
      (reg st'.data .rdx).toNat = n - s' → st'.pc = Host.addrOf (k + 38) →
      Eventually (step1 Host.exe) (Goal S p n m0) st') : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hle := hP.le
  have hs := hL.le
  have hpos := hP.pos
  have hn := n_lt h
  have ht : t < 256 := by rcases hC with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have vk : ∀ {E : Env} {R}, EnvOf E st.data R →
      ((Sym.bin .add .W64 (.reg .r8) (.reg .rax)).eval E).toNat = i + e := fun hE ↦
    add_val ((congrArg BitVec.toNat (hE.regv .r8)).trans hP.ri) ((congrArg BitVec.toNat (hE.regv .rax)).trans hP.re)
      (by omega)
  have vn : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .rdx).eval E).toNat = n - s := fun hE ↦
    (congrArg BitVec.toNat (hE.regv .rdx)).trans hP.rn
  have vf : ∀ {E : Env} {R}, EnvOf E st.data R →
      ((Sym.bin .and .W8 (.reg .r10) (.reg .r10)).eval E).toNat % 2 ^ 8 = f := fun hE ↦
    lo_and.trans ((congrArg (·.toNat % 2 ^ 8) (hE.regv .r10)).trans hf)
  have va : ∀ {E : Env} {R}, EnvOf E st.data R → (Sym.reg .r9).eval E = p + BitVec.ofNat 64 s := fun hE ↦
    (hE.regv .r9).trans hP.ra
  have vp : ∀ {E : Env} {R}, EnvOf E st.data R →
      (Sym.bin .add .W64 (.reg .r9) (.bin .add .W64 (.reg .r8) (.reg .rax))).eval E = p + BitVec.ofNat 64
        (s + (i + e)) :=
    fun hE ↦ ptr_add (va hE) (vk hE)
  have vl : ∀ {E : Env} {R}, EnvOf E st.data R →
      ((Sym.bin .sub .W64 (.reg .rdx) (.bin .add .W64 (.reg .r8) (.reg .rax))).eval E).toNat = n - (s + (i + e)) :=
    fun hE ↦ (sub_val (vn hE) (vk hE) hle).trans (Nat.sub_sub _ _ _)
  refine nwalk hp h hL.in_ win_nil w82 228 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ hE ↦ body_ok hL hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    ⟨fun E _ hE _ hc _ _ ↦ absurd (of_decide_eq_true ((ult_val (w64 (vn hE)) (w64 (vk hE))).symm.trans hc.1)) (Nat.not_lt.mpr hle), fun E st' hE hm hc hpc' hI ↦ ?_,
      fun E st' hE hm hc hpc' hI ↦ ?_, trivial⟩
  · -- skipped
    have hf1 := of_decide_eq_false ((byte_eq (vf hE) (by decide)).symm.trans (nott hc.1))
    have hJ : Junk m0.dmem (p + BitVec.ofNat 64 s) (i + e) := by
      rcases hC with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
      · exact h
      · exact h
      · exact absurd h hf1
    refine cont st' (s + (i + e)) (by omega) (.at_ hE hm hI (by decide +kernel)
      (put0 hm (hE.at_ (r := 2) rfl) (by decide) (x := .bin .add .W64 (.reg .r9)
        (.bin .add .W64 (.reg .r8) (.reg .rax)))
        (by decide +kernel) (congrArg BitVec.toNat (vp hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 8) (by decide)
        (x := .bin .sub .W64 (.reg .rdx) (.bin .add .W64 (.reg .r8) (.reg .rax))) (by decide +kernel) (vl hE)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_eq hn (by decide))))
      (leaf_word hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (by decide +kernel) (by rw [hE.mem]; exact hL.front))
      (by omega) fun ho ↦ ?_) ((hm.regs .rax _ rfl).trans (vp hE))
      ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vl hE)) hpc'
    have := ord_drop (hL.ord ho) hJ
    rwa [addr_add, Nat.sub_sub] at this
  · -- a component
    have hf0 := of_decide_eq_true ((byte_eq (vf hE) (by decide)).symm.trans (notf hc.1))
    subst hf0
    refine ret hL.in_ hE hm hI (by decide +kernel) hpc' (res_piece hL.ord hC hle hs hpos hP.e1 hP.sl
      (put0 hm (hE.at_ (r := 1) rfl) (by decide) (x := .un .trunc .W8 (.reg .rcx)) (by decide +kernel)
        (trunc_lo.trans ((congrArg (·.toNat % 2 ^ 8) (hE.regv .rcx)).trans hcx)) (by simpa using ht))
      (put hm (hE.at_ (r := 1) rfl) (o := 8) (by decide) (x := .reg .r9) (by decide +kernel)
        (congrArg BitVec.toNat (va hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 1) rfl) (o := 16) (by decide) (x := .reg .r8) (by decide +kernel)
        ((congrArg BitVec.toNat (hE.regv .r8)).trans hP.ri) (Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt (by omega) hn)
          (by decide)))
      (put0 hm (hE.at_ (r := 2) rfl) (by decide) (x := .bin .add .W64 (.reg .r9)
        (.bin .add .W64 (.reg .r8) (.reg .rax)))
        (by decide +kernel) (congrArg BitVec.toNat (vp hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 8) (by decide)
        (x := .bin .sub .W64 (.reg .rdx) (.bin .add .W64 (.reg .r8) (.reg .rax))) (by decide +kernel) (vl hE)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_eq hn (by decide))))
      (leaf_word hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (by decide +kernel) (by rw [hE.mem]; exact hL.front)))

/-! ## The loop -/

/-- **`A`'s loop**, by the bytes left. -/
theorem loopA (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (c : Nat) :
    ∀ s st, n - s ≤ c → st.pc = Host.addrOf (k + 38) → Loc S p n m0 st.data 2 s →
      reg st.data .rax = p + BitVec.ofNat 64 s → (reg st.data .rdx).toNat = n - s →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro s st hc hpc hL hax hdx
  have hs := hL.le
  have vn : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .rdx).eval E).toNat = n - s := fun hE ↦
    (congrArg BitVec.toNat (hE.regv .rdx)).trans hdx
  refine nwalk hp h hL.in_ win_nil w38 0 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ hE ↦ body_ok hL hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    ⟨fun E st' hE hm hc' hpc' hI ↦ ?_, fun E st' hE hm hc' hpc' hI ↦ ?_, trivial⟩
  · -- nothing left
    have c1 := of_decide_eq_true ((zero64 (vn hE)).symm.trans hc'.1)
    refine ret hL.in_ hE hm hI (by decide +kernel) hpc' (.inl ⟨put0 hm (hE.at_ (r := 1) rfl) (by decide)
      (x := .un .trunc .W8 (.bin .merge .W8 (.reg .rcx) (.lit 255))) (by decide +kernel)
      (trunc_lo.trans (lo_merge.trans (lit_lo (by decide)))) (by decide), fun ho ↦ ?_⟩)
    have := hL.ord ho
    rw [c1] at this
    exact not_ord_zero this
  · have c1 := of_decide_eq_false ((zero64 (vn hE)).symm.trans hc'.1)
    have next : ∀ st' i e t f, Loc S p n m0 st'.data 2 s → Pc rA p n m0 st'.data s i e →
        Cls m0.dmem (p + BitVec.ofNat 64 s) (i + e) t f → (reg st'.data .rcx).toNat % 2 ^ 8 = t →
        (reg st'.data .r10).toNat % 2 ^ 8 = f → st'.pc = Host.addrOf (k + 82) →
        Eventually (step1 Host.exe) (Goal S p n m0) st' := fun st' i e t f hL' hP hC h1 h2 h3 ↦
      endA hp h h3 hL' hP hC h1 h2 fun st2 s' hlt hL2 h4 h5 h6 ↦
        ih (n - s') (by have := hL2.le; omega) s' st2 (Nat.le_refl _) h6 hL2 h4 h5
    refine scanA hp h (n - s) 0 st' (by omega) (by omega) hpc' (hL.keep hE hm hI (by decide +kernel))
      ((hm.regs .r9 _ rfl).trans ((hE.regv .rax).trans hax))
      ((congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans (lit_toNat (by decide)))
      ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vn hE)) fun st2 i e hL2 hP h1 h2 h3 ↦ ?_
    rcases h3 with ⟨hi, h3⟩ | ⟨rfl, h3⟩
    · exact clsA hp h h3 hL2 hP hi h1 h2 fun st3 t f hL3 hP3 hC h4 h5 h6 ↦ next st3 i e t f hL3 hP3 hC h4 h5 h6
    · refine next st2 0 e 255 1 hL2 hP (.inl ⟨rfl, rfl, fun j hj ↦ ?_⟩) h1 h2 h3
      have he := hP.e1
      have hpos := hP.pos
      obtain rfl : j = 0 := by omega
      exact .inl (hP.sl (by omega))

end

end

end ProverAsm.Runtime.Topo.PathNext
