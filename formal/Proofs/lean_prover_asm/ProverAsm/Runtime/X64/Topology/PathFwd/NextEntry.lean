module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathFwd.NextB
public import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Topology.PathFwd.NextWalks

/-!
# `<Components as Iterator>::next` meets its contract: the entry

- `start`: a path without a root before its first component. A first `.`, alone or before a `/`, is a component.
- `head`: past the tests of `front` and `back`, for the four cases.
- `next_spec`: the entry's tests. The return for a `front` or `back` that is done is not reached.
-/

namespace ProverAsm.Runtime.Topo.PathNext

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG
open ProverAsm.Runtime.Topo.PathFwd
open ProverX64V3Clmul.Runtime.PathNext (code jumpTargets)

@[expose] public section

/-- A leaf of `start` that goes to the loop: the path as it was, `front` at `2`. -/
def startChk (L : SState) : Bool :=
  bodyChk L && decide (firstOverlap 2 0 8 L.mem = none) && decide (firstOverlap 2 8 8 L.mem = none) &&
    decide (findWrite 2 56 L.mem = some (.lit 2, 0)) && L.reg .rax == some (.reg .rax) && L.reg .r8 == some (.lit 2)

end

public section

section
variable {d d' : DataMem} {out c p : BitVec 64} {n t : Nat}

/-- The result for a first `/` or `.`. -/
theorem res_first (ht : 6 ≤ t) (ht' : t < 9) (hn : 0 < n) (hb : bts d p 0 = 47 ∨ bts d p 0 = 46)
    (h1 : WordAt d' out 1 t) (h2 : WordAt d' c 8 (p + BitVec.ofNat 64 1).toNat) (h3 : WordAt d' (c + 8#64) 8 (n - 1))
    (h4 : WordAt d' (c + 56#64) 1 2) : NextRes d d' out c p n :=
  .inr ⟨t, 1, ht, by omega, h1, by omega, hn, h2, h3, h4, fun _ h ↦ ord_drop h fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact hb, fun h ↦ absurd h (by omega)⟩

end

section
variable [Host] {S k : Nat} {p : BitVec 64} {n f0 h0 : Nat} {m0 : MachineData} {st : MachineState}

/-- **A path without a root, before its first component.** -/
theorem start (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hpc : st.pc = Host.addrOf (k + 132))
    (hL : Loc S p n m0 st.data 1 0) (h8 : reg st.data .r8 = BitVec.ofNat 64 2) (hax : reg st.data .rax = p)
    (h9 : (reg st.data .r9).toNat = n) (hdx : (reg st.data .rdx).toNat = n) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have p0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
  have hn := n_lt h
  have go : ∀ {Rs : List (BitVec 64 × Nat)} {E : Env} {L : SState} {st' : MachineState},
      EnvOf E st.data (regsOf 32 m0 (Os m0) Rs) → Match E L st'.data → In S 32 (NextG m0) rs kp m0 st'.data →
      startChk L = true → (reg st'.data .r9).toNat = n → st'.pc = Host.addrOf (k + 105) →
      Eventually (step1 Host.exe) (Goal S p n m0) st' := fun {Rs E L st'} hE hm hI hc h9' hpc' ↦ by
    simp only [startChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    refine loopB hp h n 0 st' (Nat.sub_le _ _) hpc' ⟨.at_ hE hm hI c1
      (leaf_word0 hm (hE.at_ (r := 2) rfl) (by decide) c2 (by rw [hE.mem]; exact hL.ptr))
      (leaf_word hm (hE.at_ (r := 2) rfl) (o := 8) (by decide) c3 (by rw [hE.mem]; exact hL.len))
      (put hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (x := .lit 2) (fun i hi ↦ ?_) (lit_toNat (by decide))
        (by decide)) hL.le hL.ord, hm.regs _ _ c6⟩ ((hE.keepR hm c5).trans (hax.trans p0.symm)) h9'
    obtain rfl : i = 0 := by omega
    exact c4
  have rax1 : ∀ {E : Env} {R}, EnvOf E st.data R →
      (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval E = p + BitVec.ofNat 64 1 := fun hE ↦ by
    rw [add64, hE.regv, show st.data.regs.get64 .rax = p from hax]
    rfl
  by_cases h0 : n = 0
  · refine nwalk hp h hL.in_ win_nil w132 0 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ allOf_append (allOf_append (body_ok hL hE) ⟨h8, trivial⟩)
        ⟨eq_ofNat (h9.trans h0), eq_ofNat (hdx.trans h0), trivial⟩) (fun _ _ ↦ trivial)
      (fun _ _ _ hw ↦ nomatch hw) ⟨fun _ _ hE hm _ hpc' hI ↦ go hE hm hI (by decide +kernel)
        ((congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans ((lit_toNat (by decide)).trans h0.symm)) hpc', trivial⟩
  have al : ∀ {w : Nat} {E : Env}, EnvOf E st.data (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (0 + 0), w)]) →
      (Sym.reg .rax).eval E = E.base 3 + BitVec.ofInt 64 0 := fun hE ↦ by
    exact alias_at hE (r := 3) rfl ((hE.regv .rax).trans (hax.trans p0.symm))
  have b46 : ∀ {w : Nat} {E : Env}, EnvOf E st.data (regsOf 32 m0 (Os m0) [(p + BitVec.ofNat 64 (0 + 0), w)]) →
      ((Sym.load 3 0 1).eval E).toNat % 2 ^ 8 = bts m0.dmem p 0 := fun hE ↦
    (win_byte h hL.in_ hE (o := 0) (by omega)).trans (by rw [p0])
  by_cases h1 : n = 1
  · refine nwalk hp h hL.in_ (win_one (s := 0) (j := 0) (w := 1) (by decide) (by omega)) w132a 0 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ allOf_append (allOf_append (body_ok hL hE) ⟨h8, trivial⟩)
        ⟨eq_ofNat (h9.trans h1), eq_ofNat (hdx.trans h1), trivial⟩) (fun _ hE ↦ ⟨al hE, trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) ⟨fun E st' hE hm hc hpc' hI ↦ ?_, fun _ _ hE hm _ hpc' hI ↦
        go hE hm hI (by decide +kernel)
          ((congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans ((lit_toNat (by decide)).trans h1.symm)) hpc', trivial⟩
    exact ret hL.in_ hE hm hI (by decide +kernel) hpc' (res_first (t := 7) (by decide) (by decide) (by omega)
      (.inr (of_decide_eq_true ((byte_eq (b46 hE) (by decide)).symm.trans hc.1)))
      (put0 hm (hE.at_ (r := 1) rfl) (by decide) (x := .un .trunc .W8 (.bin .merge .W8 (.reg .rcx) (.lit 7)))
        (by decide +kernel) (trunc_lo.trans (lo_merge.trans (lit_lo (by decide)))) (by decide))
      (put0 hm (hE.at_ (r := 2) rfl) (by decide) (x := .bin .add .W64 (.reg .rax) (.lit 1)) (by decide +kernel)
        (congrArg BitVec.toNat (rax1 hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 8) (by decide) (x := .lit 0) (by decide +kernel)
        ((lit_toNat (by decide)).trans (by omega)) (Nat.lt_of_lt_of_eq (by omega : n - 1 < 2 ^ 64) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (x := .lit 2) (by decide +kernel) (lit_toNat (by decide))
        (by decide)))
  · have v9 : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .r9).eval E).toNat = n := fun hE ↦
      (congrArg BitVec.toNat (hE.regv .r9)).trans h9
    have vdx : ∀ {E : Env} {R}, EnvOf E st.data R → ((Sym.reg .rdx).eval E).toNat = n := fun hE ↦
      (congrArg BitVec.toNat (hE.regv .rdx)).trans hdx
    have no1 : ∀ {E : Env} {R}, EnvOf E st.data R →
        (SBool.cmp .eq .W64 (.reg .r9) (.lit 1)).eval E = true → False := fun hE hc ↦
      h1 (of_decide_eq_true ((eq_val (w64 (v9 hE)) (w64 (lit_toNat (by decide)))).symm.trans hc))
    refine nwalk hp h hL.in_ (win_one (s := 0) (j := 0) (w := 2) (by decide) (by omega)) w132b 240 (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc
      (fun _ hE ↦ allOf_append (body_ok hL hE) ⟨h8, trivial⟩) (fun _ hE ↦ ⟨al hE, trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw)
      ⟨fun _ _ hE hm _ hpc' hI ↦ go hE hm hI (by decide +kernel)
          ((congrArg BitVec.toNat (hE.keepR hm (q := .r9) rfl)).trans h9) hpc',
        fun _ _ hE _ hc _ _ ↦ absurd (of_decide_eq_true ((zero64 (vdx hE)).symm.trans hc.1)) h0,
        fun _ _ hE _ hc _ _ ↦ (no1 hE hc.2.2.1).elim,
        fun _ _ hE _ hc _ _ ↦ (no1 hE hc.2.1).elim,
        fun _ _ hE hm _ hpc' hI ↦ go hE hm hI (by decide +kernel)
          ((congrArg BitVec.toNat (hE.keepR hm (q := .r9) rfl)).trans h9) hpc',
        fun _ _ hE hm _ hpc' hI ↦ go hE hm hI (by decide +kernel)
          ((congrArg BitVec.toNat (hE.keepR hm (q := .r9) rfl)).trans h9) hpc',
        fun _ _ hE _ hc _ _ ↦ absurd (of_decide_eq_true ((zero64 (vdx hE)).symm.trans hc.1)) h0,
        fun E st' hE hm hc hpc' hI ↦ ?_, trivial⟩
    exact ret hL.in_ hE hm hI (by decide +kernel) hpc' (res_first (t := 7) (by decide) (by decide) (by omega)
      (.inr (of_decide_eq_true ((byte_eq (b46 hE) (by decide)).symm.trans (notf hc.2.2.1))))
      (put0 hm (hE.at_ (r := 1) rfl) (by decide) (x := .un .trunc .W8 (.bin .merge .W8 (.reg .rcx) (.lit 7)))
        (by decide +kernel) (trunc_lo.trans (lo_merge.trans (lit_lo (by decide)))) (by decide))
      (put0 hm (hE.at_ (r := 2) rfl) (by decide) (x := .bin .add .W64 (.reg .rax) (.lit 1)) (by decide +kernel)
        (congrArg BitVec.toNat (rax1 hE)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 8) (by decide) (x := .bin .sub .W64 (.reg .rdx) (.lit 1)) (by decide +kernel)
        (sub_val (vdx hE) (lit_toNat (by decide)) (by omega))
        (Nat.lt_of_lt_of_eq (by omega : n - 1 < 2 ^ 64) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (x := .lit 2) (by decide +kernel) (lit_toNat (by decide))
        (by decide)))

/-! ## Past the entry's tests -/

/-- **Past the tests of `front` and `back`**: `front` in R10, `back` in R8. -/
theorem head (hp : NativeRustcX64.Placed code k) (h : NextPre S p n f0 h0 m0) (hpc : st.pc = Host.addrOf (k + 24))
    (hL : Loc S p n m0 st.data f0 0) (h8 : reg st.data .r8 = BitVec.ofNat 64 2)
    (h10 : reg st.data .r10 = BitVec.ofNat 64 f0) (hh : WordAt st.data.dmem (reg m0 .rsi + 58#64) 1 h0) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have p0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
  have hn := n_lt h
  have c0 : reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi := BitVec.add_zero _
  have vp : ∀ {E : Env} {R}, EnvOf E st.data (regsOf 32 m0 (Os m0) R) → (Sym.load 2 0 8).eval E = p := fun hE ↦ by
    have h1 := hL.ptr
    rw [p0] at h1
    rw [hE.load (r := 2) rfl (by rw [c0]; exact h1), ofNat_num]
  have vn : ∀ {E : Env} {R}, EnvOf E st.data (regsOf 32 m0 (Os m0) R) → ((Sym.load 2 8 8).eval E).toNat = n :=
    fun hE ↦ hE.loadN (r := 2) rfl hL.len hn
  have hr : ∀ {E : Env}, EnvOf E st.data (regsOf 32 m0 (Os m0) []) →
      AllOf (fun q ↦ st.data.regs.get64 q.1 = q.2.eval E) (bodyB ++ [(.r10, .lit f0)]) := fun hE ↦
    allOf_append (allOf_append (body_ok hL hE) ⟨h8, trivial⟩) ⟨h10, trivial⟩
  have hk : h0 < 2 ^ 8 → ∀ E, EnvOf E st.data (regsOf 32 m0 (Os m0) []) → ∀ w ∈ [(⟨2, 58, 1, .lit h0⟩ : Write)],
      ∀ i < w.n, E.mem0.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval E) i) :=
    fun hb E hE w hw ↦ by
      rw [List.mem_singleton] at hw
      subst hw
      exact known_byte hE hb hh
  have hh0 : h0 = 0 ∨ h0 = 1 := by have := h.root; omega
  rcases h.front with rfl | rfl <;> rcases hh0 with rfl | rfl
  · -- the start, no root
    refine nwalk hp h hL.in_ win_nil w24b 0 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc (fun _ hE ↦ hr hE)
      (fun _ _ ↦ trivial) (hk (by decide)) ⟨fun E st' hE hm _ hpc' hI ↦ ?_, trivial⟩
    exact start hp h hpc' (hL.keep hE hm hI (by decide +kernel)) (hm.regs .r8 (.lit 2) rfl)
      ((hm.regs .rax _ rfl).trans (vp hE)) ((congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vn hE))
      ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vn hE))
  · -- the root
    refine nwalk hp h hL.in_ win_nil w24a 234 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc (fun _ hE ↦ hr hE)
      (fun _ _ ↦ trivial) (hk (by decide)) ⟨fun _ _ hE _ hc _ _ ↦ absurd (of_decide_eq_true ((zero64 (vn hE)).symm.trans hc.1))
        (Nat.ne_of_gt (h.slash rfl rfl).1),
        fun E st' hE hm _ hpc' hI ↦ ?_, trivial⟩
    obtain ⟨n0, b0⟩ := h.slash rfl rfl
    exact ret hL.in_ hE hm hI (by decide +kernel) hpc' (res_first (t := 6) (by decide) (by decide) n0 (.inl b0)
      (put0 hm (hE.at_ (r := 1) rfl) (by decide)
        (x := .un .trunc .W8 (.bin .merge .W8 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 6)))
        (by decide +kernel) (trunc_lo.trans (lo_merge.trans (lit_lo (by decide)))) (by decide))
      (put0 hm (hE.at_ (r := 2) rfl) (by decide) (x := .bin .add .W64 (.load 2 0 8) (.lit 1)) (by decide +kernel)
        (congrArg BitVec.toNat (show (Sym.bin .add .W64 (.load 2 0 8) (.lit 1)).eval E = p + BitVec.ofNat 64 1 by
          rw [add64, vp hE]; rfl)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 8) (by decide) (x := .bin .sub .W64 (.load 2 8 8) (.lit 1))
        (by decide +kernel) (sub_val (vn hE) (lit_toNat (by decide)) n0)
        (Nat.lt_of_lt_of_eq (by omega : n - 1 < 2 ^ 64) (by decide)))
      (put hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) (x := .lit 2) (by decide +kernel) (lit_toNat (by decide))
        (by decide)))
  · -- the body, no root
    refine nwalk hp h hL.in_ win_nil w24d 0 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc (fun _ hE ↦ hr hE)
      (fun _ _ ↦ trivial) (hk (by decide)) ⟨fun E st' hE hm hc hpc' hI ↦ ?_, fun E st' hE hm hc hpc' hI ↦ ?_, trivial⟩
    · have c1 := of_decide_eq_true ((zero64 (vn hE)).symm.trans hc.1)
      exact ret hL.in_ hE hm hI (by decide +kernel) hpc' (.inl ⟨put0 hm (hE.at_ (r := 1) rfl) (by decide)
        (x := .un .trunc .W8 (.bin .merge .W8 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 255))) (by decide +kernel)
        (trunc_lo.trans (lo_merge.trans (lit_lo (by decide)))) (by decide), fun ho ↦ not_ord_zero (c1 ▸ ho)⟩)
    · have c1 := of_decide_eq_false ((zero64 (vn hE)).symm.trans hc.1)
      exact pieceB (s := 0) hp h (Nat.pos_of_ne_zero c1) hpc'
        ⟨hL.keep hE hm hI (by decide +kernel), hm.regs .r8 (.lit 2) rfl⟩
        ((hm.regs .rax _ rfl).trans ((vp hE).trans p0.symm))
        ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (lit_toNat (by decide)))
        ((congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans (vn hE)) fun s' st2 _ h1 h2 h3 h4 ↦
          loopB hp h _ s' st2 (Nat.le_refl _) h1 h2 h3 h4
  · -- the body, the root taken
    refine nwalk hp h hL.in_ win_nil w24c 0 (by decide +kernel) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc (fun _ hE ↦ hr hE)
      (fun _ _ ↦ trivial) (hk (by decide)) ⟨fun E st' hE hm _ hpc' hI ↦ ?_, trivial⟩
    exact loopA hp h n 0 st' (Nat.sub_le _ _) hpc' (hL.keep hE hm hI (by decide +kernel))
      ((hm.regs .rax _ rfl).trans ((vp hE).trans p0.symm)) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans (vn hE))

/-! ## The entry -/

omit [Host] in
/-- The tests of `front` and `back`: neither is done. -/
theorem tests [Kraken.Labels] {E : Env} : (SBool.cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.bin .merge .W8 (.reg .rax) (.lit 0)) (.lit 0))
    (.bin .merge .W8 (.bin .merge .W8 (.reg .rcx) (.lit 0))
      (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.lit 0)) (.bin .merge .W8 (.reg .rax) (.lit 0))))) (.lit 0)).eval E =
    true := by
  refine (byte_eq (x := 0) ?_ (by decide)).trans rfl
  simp only [lo_or, lo_merge, lit_lo (c := 0) (by decide), Nat.or_zero]

/-- The entry's walk leaves the state of `head`. -/
theorem entry_leaf (h : NextPre S p n f0 h0 m0) {E : Env} {L : SState}
    (hE : EnvOf E m0 (regsOf 32 m0 (Os m0) [])) (hm : Match E L st.data) (hI : In S 32 (NextG m0) [] kp m0 st.data)
    (hs : savesOk L rs = true) (hc : keepChk L = true) : Loc S p n m0 st.data f0 0 := by
  have hp0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
  have hI' := hI.save (rs := rs) (saves_written hE hm hs (by decide))
  simp only [keepChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  exact .at_ hE hm hI' c1
    (leaf_word0 hm (hE.at_ (r := 2) rfl) (by decide) c2 (by rw [hE.mem, hp0]; exact h.comps.ptr))
    (leaf_word hm (hE.at_ (r := 2) rfl) (o := 8) (by decide) c3 (by rw [hE.mem]; exact h.comps.len))
    (leaf_word hm (hE.at_ (r := 2) rfl) (o := 56) (by decide) c4 (by rw [hE.mem]; exact h.comps.front))
    (Nat.zero_le _) fun ho ↦ by rw [hp0]; exact ho

/-- **`<Components as Iterator>::next` meets its contract.** -/
theorem next_spec (hp : NativeRustcX64.Placed code k) (hk : Kraken.label! nextLabel = Host.addrOf k) (hS : 32 ≤ S) : NextSpec S := by
  intro p n f0 h0 m0 h
  have F : Fn S 32 32 (NextG m0) [] m0 := ⟨h.stk, hS, Nat.le_refl _, fun _ h ↦ (nomatch h), (fn h).out⟩
  obtain ⟨h1, h2, h3⟩ := win_ok h (Rs := []) win_nil
  have rr : ∀ E, EnvOf E m0 (regsOf 32 m0 (Os m0) []) → AllOf (fun q ↦ m0.regs.get64 q.1 = q.2.eval E)
      ([(.rsp, .ptr 0 32), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] : List (Reg64 × Sym)) := fun E hE ↦
    ⟨((hE.ptr (r := 0) (o := 32) rfl rfl).trans fr_top).symm, (hE.ptr0 (r := 1) rfl).symm,
      (hE.ptr0 (r := 2) rfl).symm, trivial⟩
  have kk : ∀ E, EnvOf E m0 (regsOf 32 m0 (Os m0) []) →
      ∀ w ∈ [(⟨2, 56, 1, .lit f0⟩ : Write), ⟨2, 57, 1, .lit 2⟩], ∀ i < w.n,
        E.mem0.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval E) i) := fun E hE w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact known_byte hE (by have := h.front; omega) h.comps.front
    · exact known_byte hE (by decide) h.back
  have root : ∀ {E : Env} {L : SState} {st' : MachineState}, EnvOf E m0 (regsOf 32 m0 (Os m0) []) →
      Match E L st'.data → firstOverlap 2 58 1 L.mem = none → WordAt st'.data.dmem (reg m0 .rsi + 58#64) 1 h0 :=
    fun hE hm hc ↦ leaf_word hm (hE.at_ (r := 2) rfl) (o := 58) (by decide) hc (by rw [hE.mem]; exact h.comps.root)
  have hpc : (⟨m0, Kraken.label! nextLabel⟩ : MachineState).pc = Host.addrOf (k + 0) := hk
  rcases h.front with rfl | rfl
  · refine In.walk (kp := kp) hp F (st := ⟨m0, _⟩) (.start F h.df.df) (Os m0) [] h1 h2 h3 wE1 0 lims (by decide +kernel)
      ⟨rfl, rfl, rfl, trivial⟩ rfl
      hpc rr (fun _ _ ↦ trivial) kk (fun E hE q hq ↦ lims_ok h hE hq) fun lf hlf E st' hE hh hI _ ↦ ?_
    obtain ⟨hm, hc, hpc'⟩ := hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact head hp h hpc' (entry_leaf h hE hm hI (by decide +kernel) (by decide +kernel)) (hm.regs .r8 (.lit 2) rfl)
        (hm.regs .r10 _ rfl) (root hE hm (by decide +kernel))
    · exact absurd (hc.1.symm.trans tests) (by decide)
  · refine In.walk (kp := kp) hp F (st := ⟨m0, _⟩) (.start F h.df.df) (Os m0) [] h1 h2 h3 wE2 0 lims (by decide +kernel)
      ⟨rfl, rfl, rfl, trivial⟩ rfl
      hpc rr (fun _ _ ↦ trivial) kk (fun E hE q hq ↦ lims_ok h hE hq) fun lf hlf E st' hE hh hI _ ↦ ?_
    obtain ⟨hm, hc, hpc'⟩ := hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact head hp h hpc' (entry_leaf h hE hm hI (by decide +kernel) (by decide +kernel)) (hm.regs .r8 (.lit 2) rfl)
        (hm.regs .r10 _ rfl) (root hE hm (by decide +kernel))
    · exact absurd (hc.1.symm.trans tests) (by decide)

end

end

#guard_axioms next_spec

end ProverAsm.Runtime.Topo.PathNext
