module

public import ProverAsm.Runtime.X64.Topology.PathBack.Contract
public import ProverAsm.Runtime.X64.Topology.PathBack.Val
public import ProverAsm.Runtime.X64.Topology.PathBack.NextWalks
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.NextWalks

/-!
# `Components::next_back`: its states, its callee and its return

`Bs` is what holds in every state of the body, `Cp` the fields of `self`, `Bd` a loop's state: the path cut to `len`
bytes, all that was cut being separators and dots. `Bs.walk` is a walk from such a state, `parse_call` the call,
`at261` and `at263` the return with and without a tag to write.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Next

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratch_iff scratchRet_iff)
open ProverX64V3Clmul.Runtime.PathNextBack (code jumpTargets)

@[expose] public section

/-- A last component of three bytes or more, after a separator. -/
def Named (n : Nat) (b : Nat → Nat) : Prop :=
  ∃ s, 0 < s ∧ s + 4 ≤ n ∧ b s = 47 ∧ ∀ i, s < i → i < n → b i ≠ 47

/-- Three bytes or more with no separator but perhaps the first. -/
def Single (n : Nat) (b : Nat → Nat) : Prop := 3 ≤ n ∧ ∀ i, 1 ≤ i → i < n → b i ≠ 47

/-- **The fields of `self`** but the back's state. -/
structure Cp (m0 : MachineData) (p : BitVec 64) (len R : Nat) (m : MachineData) : Prop where
  ptr : WordAt m.dmem (reg m0 .rsi + BitVec.ofNat 64 0) 8 p.toNat
  len : WordAt m.dmem (reg m0 .rsi + BitVec.ofNat 64 8) 8 len
  front : WordAt m.dmem (reg m0 .rsi + BitVec.ofNat 64 56) 1 1
  root : WordAt m.dmem (reg m0 .rsi + BitVec.ofNat 64 58) 1 R

/-- **Every state of the body.** -/
structure Bs (S : Nat) (m0 m : MachineData) : Prop where
  i : In S 128 (NextG m0) rs kp m0 m
  rsp : reg m .rsp = fr 128 m0 + 8#64
  rbp : reg m .rbp = fr 128 m0 + 120#64
  rbx : reg m .rbx = reg m0 .rdi
  r14 : reg m .r14 = reg m0 .rsi

/-- What is known of a path of `n` bytes cut to `len`, no component yet. -/
structure Cut (n : Nat) (b : Nat → Nat) (len : Nat) : Prop where
  le : len ≤ n
  dots : ∀ i, len ≤ i → i < n → b i = 47 ∨ b i = 46
  nm : Named n b ∨ Single n b → len = n

/-- **A loop's state.** -/
structure Bd (S : Nat) (p : BitVec 64) (n R : Nat) (m0 : MachineData) (len : Nat) (m : MachineData) : Prop
    extends Bs S m0 m where
  cp : Cp m0 p len R m
  cut : Cut n (bts m0.dmem p) len

/-- What the function's run reaches. -/
def Goal (S : Nat) (p : BitVec 64) (n R : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S (NextG m0) m0 st.data ∧
    ∃ n' t, NextPost n (bts m0.dmem p) n' t ∧ CompsAt st.data.dmem (reg m0 .rsi) p n' 1 R ∧
      WordAt st.data.dmem (reg m0 .rdi) 1 t

/-- The regions a walk writes besides the frame. -/
abbrev outs (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 56), (reg m0 .rsi, 59)]

end

public section

/-! ## The path -/

section
variable {n l len : Nat} {b : Nat → Nat} {c z t : Nat}

theorem Cut.all (b : Nat → Nat) : Cut n b n :=
  ⟨Nat.le_refl n, fun i h1 h2 ↦ absurd h2 (by omega), fun _ ↦ rfl⟩

/-- A name is the last component, cut with its separator. -/
theorem _root_.ProverAsm.Runtime.Topo.PathBack.LastComp.named {s : Nat} (h : LastComp n l b c z t) (hl : l ≤ 1)
    (h0 : 0 < s) (hn : s + 4 ≤ n)
    (hs : b s = 47) (hno : ∀ i, s < i → i < n → b i ≠ 47) : t = 9 ∧ n - z = s := by
  have h1 : s < c := Classical.byContradiction fun hc ↦ h.nos s (by omega) (by omega) hs
  have h2 : c = s + 1 ∧ z = n - s := by
    have h3 := h.cn
    rcases h.sep with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · omega
    · have h7 : ¬ s < c - 1 := fun h8 ↦ hno (c - 1) h8 (by omega) h5
      omega
  obtain ⟨rfl, rfl⟩ := h2
  refine ⟨?_, by omega⟩
  rw [h.tag]
  unfold tagOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The only component is the last one, cut with what is before it but a root. -/
theorem _root_.ProverAsm.Runtime.Topo.PathBack.LastComp.single (h : LastComp n l b c z t) (hl : l ≤ 1) (hs : Single n b) :
    n - z ≤ 1 ∧ (t = 8 ∨ t = 9) := by
  obtain ⟨h3, hno⟩ := hs
  have h1 := h.cn
  have h2 : c ≤ 1 ∧ n - z ≤ 1 := by
    rcases h.sep with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · omega
    · have h7 : ¬ 1 ≤ c - 1 := fun h8 ↦ hno (c - 1) h8 (by omega) h5
      omega
  refine ⟨h2.2, h.tags.resolve_left fun h4 ↦ ?_⟩
  subst h4
  have h5 := tagOf_eq h.tag.symm
  omega

/-- **A component that is none** is cut off. -/
theorem Cut.step (h : Cut n b len) (hz : LastComp len l b c z 255) (hl : l ≤ 1) : Cut n b (len - z) := by
  have h1 := h.le
  refine ⟨by omega, fun i h2 h3 ↦ ?_, fun hn ↦ ?_⟩
  · by_cases h4 : len ≤ i
    · exact h.dots i h4 h3
    · have h5 := tagOf_eq hz.tag.symm
      have h6 := hz.cn
      rcases hz.sep with ⟨h7, h8⟩ | ⟨h7, h8, h9⟩
      · obtain ⟨h9, h10⟩ := h5.resolve_left (by omega)
        obtain rfl : i = c := by omega
        exact .inr h10
      · by_cases h10 : i = c - 1
        · rw [h10]
          exact .inl h8
        · obtain ⟨h11, h12⟩ := h5.resolve_left (by omega)
          obtain rfl : i = c := by omega
          exact .inr h12
  · obtain rfl := h.nm hn
    rcases hn with ⟨s, h2, h3, h4, h5⟩ | hn
    · exact absurd (hz.named hl h2 h3 h4 h5).1 (by decide)
    · exact absurd (hz.single hl hn).2 (by decide)

/-- **A component** is the result. -/
theorem Cut.found (h : Cut n b len) (hz : LastComp len l b c z t) (hl : l ≤ 1) (h0 : l = 1 → b 0 < 128) (ht : t ≠ 255) :
    NextPost n b (len - z) t := by
  have h1 := h.le
  have h2 := hz.tags
  refine ⟨by omega, fun h3 ↦ by omega, .inr (.inr ⟨by omega, by omega, ?_⟩), fun s h3 h4 h5 h6 ↦ ?_,
    fun h3 h4 ↦ ?_, fun _ ↦ hz.edge hl h0⟩
  · have h3 : ¬ (len - c = 0 ∨ (len - c = 1 ∧ b c = 46)) := fun h4 ↦ ht (by
      rw [hz.tag]
      unfold tagOf
      rw [ite_eq_left h4])
    rcases hz.sep with ⟨h4, h5⟩ | ⟨h4, -, h5⟩ <;> omega
  · obtain rfl := h.nm (.inl ⟨s, h3, h4, h5, h6⟩)
    exact hz.named hl h3 h4 h5 h6
  · obtain rfl := h.nm (.inr ⟨h3, h4⟩)
    exact hz.single hl ⟨h3, h4⟩

/-- No name in a path of a byte or none. -/
theorem Cut.short (h : Cut n b len) (h1 : len ≤ 1) {s : Nat} (h2 : 0 < s) (h3 : s + 4 ≤ n) (h4 : b s = 47)
    (h5 : ∀ i, s < i → i < n → b i ≠ 47) : False := by
  have := h.nm (.inl ⟨s, h2, h3, h4, h5⟩)
  omega

theorem Cut.short_one (h : Cut n b len) (h1 : len ≤ 1) (h2 : 3 ≤ n) (h3 : ∀ i, 1 ≤ i → i < n → b i ≠ 47) : False := by
  have := h.nm (.inr ⟨h2, h3⟩)
  omega

end

/-! ## The frame -/

section
variable {S S0 : Nat} {p : BitVec 64} {n len R : Nat} {m0 m : MachineData}

theorem fn0 (h : NextPre S p n R m0) (hS : 128 ≤ S) : Fn S 128 128 (NextG m0) [] m0 :=
  ⟨h.stk, hS, Nat.le_refl _, fun _ h ↦ (nomatch h), fun q hq ↦ by
    rcases hq with hq | hq <;> obtain ⟨j, hj, rfl⟩ := inRange_off hq
    · exact h.out.2.2 j hj
    · exact h.self.2.2 j hj⟩

theorem fn (h : NextPre S p n R m0) (hS : 128 ≤ S) : Fn S 128 80 (NextG m0) rs m0 :=
  (fn0 h hS).re (by decide) (by decide)

/-- The path is not written. -/
theorem path_out (h : NextPre S p n R m0) : ∀ i < n, ¬ NextG m0 (p + BitVec.ofNat 64 i) := fun i hi hq ↦ by
  have h0 : 0 < n := by omega
  have h1 := Hrk.inRange_at h.path.2.1 hi
  rcases hq with hq | hq
  · exact not_inRange_of_apart h.out.2.1 h.path.2.1 (h.sepOut h0) hq h1
  · exact not_inRange_of_apart h.self.2.1 h.path.2.1 (h.sepSelf h0) hq h1

/-- The regions of a walk that reads the first `sz` bytes of the path. -/
theorem path_reg (h : NextPre S p n R m0) {sz : Nat} (h0 : 0 < sz) (hs : sz ≤ n) :
    ∀ r ∈ [(p, sz)], (Off S m0 r.1 r.2 ∧ 0 < r.2) ∧ Apart (reg m0 .rdi) 56 r.1 r.2 ∧ Apart (reg m0 .rsi) 59 r.1 r.2 :=
  fun r hr ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    have h1 := h.path.part (o := 0) (k := sz) (by omega) h0
    rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at h1
    have h2 := h.sepOut (by omega)
    have h3 := h.sepSelf (by omega)
    unfold Apart at h2 h3
    refine ⟨⟨h1, h0⟩, ?_, ?_⟩
    · show (reg m0 .rdi).toNat + 56 ≤ p.toNat ∨ p.toNat + sz ≤ (reg m0 .rdi).toNat
      omega
    · show (reg m0 .rsi).toNat + 59 ≤ p.toNat ∨ p.toNat + sz ≤ (reg m0 .rsi).toNat
      omega

/-- The registers of the body, as the walks name them. -/
theorem Bs.regs [Kraken.Labels] (h : Bs S m0 m) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 128 m0 (outs m0) Rs)) :
    AllOf (fun v : Reg64 × Sym ↦ m.regs.get64 v.1 = v.2.eval E) body :=
  ⟨h.rsp.trans (hE.ptr (r := 0) (o := 8) rfl rfl).symm, h.rbp.trans (hE.ptr (r := 0) (o := 120) rfl rfl).symm,
    h.rbx.trans (hE.ptr0 (r := 1) rfl).symm, h.r14.trans (hE.ptr0 (r := 2) rfl).symm, trivial⟩

/-- The body's state at a leaf that keeps its registers. -/
theorem Bs.leaf [Kraken.Labels] {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 128 m0 (outs m0) Rs)) {L : SState} {m1 : MachineData} (hm : Match E L m1)
    (h1 : In S 128 (NextG m0) rs kp m0 m1) (q1 : L.reg .rsp = some (.ptr 0 8)) (q2 : L.reg .rbp = some (.ptr 0 120))
    (q3 : L.reg .rbx = some (.ptr 1 0)) (q4 : L.reg .r14 = some (.ptr 2 0)) : Bs S m0 m1 where
  i := h1
  rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
  rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 120) rfl rfl)
  rbx := hE.ptrR hm (r := 1) rfl q3
  r14 := hE.ptrR hm (r := 2) rfl q4

/-- `self` at a leaf that writes no more of it than the back's state. -/
theorem Cp.leaf [Kraken.Labels] (h : Cp m0 p len R m) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 128 m0 (outs m0) Rs)) {L : SState} {m1 : MachineData} (hm : Match E L m1)
    (hw : ((List.range 59).all fun i ↦ i == 57 || findWrite 2 i L.mem == none) = true) : Cp m0 p len R m1 := by
  have hn : ∀ o k, (o + k ≤ 57 ∨ 58 ≤ o) → o + k ≤ 59 → ∀ i < k, findWrite 2 (o + i) L.mem = none :=
    fun o k h1 h2 i hi ↦ by
      have h3 := List.all_eq_true.mp hw (o + i) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, beq_iff_eq] at h3
      exact h3.resolve_left (by omega)
  exact ⟨hE.wordKeep hm (r := 2) rfl (by decide) (hn 0 8 (by decide) (by decide)) h.ptr,
    hE.wordKeep hm (r := 2) rfl (by decide) (hn 8 8 (by decide) (by decide)) h.len,
    hE.wordKeep hm (r := 2) rfl (by decide) (hn 56 1 (by decide) (by decide)) h.front,
    hE.wordKeep hm (r := 2) rfl (by decide) (hn 58 1 (by decide) (by decide)) h.root⟩

/-- `self` at a leaf that writes its length. -/
theorem Cp.cut [Kraken.Labels] (h : Cp m0 p len R m) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 128 m0 (outs m0) Rs)) {L : SState} {m1 : MachineData} (hm : Match E L m1) {v : Sym}
    {len' : Nat} (hw : ((List.range 59).all fun i ↦ i == 57 || (8 ≤ i && i < 16) || findWrite 2 i L.mem == none) = true)
    (hv : ∀ i < 8, findWrite 2 (8 + i) L.mem = some (v, i)) (hl : (v.eval E).toNat = len') : Cp m0 p len' R m1 := by
  have hn : ∀ o k, (o + k ≤ 8 ∨ (16 ≤ o ∧ o + k ≤ 57) ∨ 58 ≤ o) → o + k ≤ 59 →
      ∀ i < k, findWrite 2 (o + i) L.mem = none := fun o k h1 h2 i hi ↦ by
    have h3 := List.all_eq_true.mp hw (o + i) (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
    exact h3.resolve_left (by omega)
  have h1 := word_written hm (r := 2) (o := 8) (n := 8) (b := reg m0 .rsi) (sz := 59) (hE.at_ rfl) (by decide) hv
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [hl] at h1
  exact ⟨hE.wordKeep hm (r := 2) rfl (by decide) (hn 0 8 (by decide) (by decide)) h.ptr, h1,
    hE.wordKeep hm (r := 2) rfl (by decide) (hn 56 1 (by decide) (by decide)) h.front,
    hE.wordKeep hm (r := 2) rfl (by decide) (hn 58 1 (by decide) (by decide)) h.root⟩

/-- The contract's form. -/
theorem Cp.comps (h : Cp m0 p len R m) : CompsAt m.dmem (reg m0 .rsi) p len 1 R := by
  have h1 := h.ptr
  rw [show reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi from BitVec.add_zero _] at h1
  exact ⟨h1, h.len, h.front, h.root⟩

/-- **The first byte of the result copied from the callee's**, in a walk that copies it. -/
theorem out_copied [Kraken.Labels] {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 128 m0 (outs m0) Rs)) {L : SState} {m1 : MachineData} (hm : Match E L m1) {t : Nat}
    (ht : ((Sym.load 0 24 8).eval E).toNat % 256 = t) (hw : findWrite 1 0 L.mem = some (.load 0 24 8, 0)) :
    WordAt m1.dmem (reg m0 .rdi) 1 t := by
  have h1 := byte_written hm (r := 1) (o := 0) (sz := 56) (b := reg m0 .rdi) (hE.at_ rfl) (by decide) hw
  rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at h1
  have h2 := wordAt_get h1
  rw [show (byteOf ((Sym.load 0 24 8).eval E) 0).toNat = t from ?_] at h2
  · exact h2
  · unfold byteOf
    rw [UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact ht

end

section
variable [Host] {S S0 k : Nat} {p : BitVec 64} {n len R : Nat} {m0 : MachineData}

/-- **A walk from a state of the body**, that reads `Rs` of the path. -/
theorem Bs.walk (hp : NativeRustcX64.Placed code k) (hP : NextPre S p n R m0) (hS : 128 ≤ S) {st : MachineState}
    (h : Bs S m0 st.data) (Rs : List (BitVec 64 × Nat))
    (hRs : ∀ r ∈ Rs, (Off S m0 r.1 r.2 ∧ 0 < r.2) ∧ Apart (reg m0 .rdi) 56 r.1 r.2 ∧ Apart (reg m0 .rsi) 59 r.1 r.2)
    {sizes ro cuts : List Nat} {i : Nat} (regs' : List (Reg64 × Sym)) {lv : List Leaf}
    (hw : run code jumpTargets cuts i (cutS sizes ro (body ++ regs')) = some lv) (j : Nat)
    (hchk : lv.all (leafOk j [(0, 0, 80), (1, 0, 56), (2, 0, 59)] kp) = true)
    (hsz : RegionsOk sizes (regsOf 128 m0 (outs m0) Rs)) (hro : ro = List.range' 3 Rs.length)
    (hpc : st.pc = Host.addrOf (k + i))
    (hr : ∀ E, EnvOf E st.data (regsOf 128 m0 (outs m0) Rs) →
      AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval E) regs') {Q : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ E st', EnvOf E st.data (regsOf 128 m0 (outs m0) Rs) → lf.Holds E k st' →
      In S 128 (NextG m0) rs kp m0 st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine h.i.walk hp (fn hP hS) (outs m0) Rs (fun r hr ↦ ?_)
    (.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)) (fun w hw r hr ↦ ?_) hw j [(1, 0, 56),
      (2, 0, 59)] hchk hsz hro
    hpc (fun E hE ↦ ?_) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw) (fun E hE q hq ↦ ?_)
    fun lf hlf E st' hE hh h1 _ ↦ cont lf hlf E st' hE hh h1
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact ⟨hP.out, Nat.succ_pos _⟩
    · exact ⟨hP.self, Nat.succ_pos _⟩
    · exact (hRs r hr).1
  · rw [List.mem_singleton] at hr
    subst hr
    exact hP.sep
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (hRs r hr).2.1
    · exact (hRs r hr).2.2
  · obtain ⟨g1, g2, g3, g4, -⟩ := h.regs hE
    exact ⟨g1, g2, g3, g4, hr E hE⟩
  · rcases inLim_cons.mp hq with hq | hq
    · have h2 := hE.lim (r := 1) rfl hq
      exact .inl ((Sym.inRange_iff hP.out.2.1).mpr (by omega))
    · have h2 := hE.lim (r := 2) rfl hq
      exact .inr ((Sym.inRange_iff hP.self.2.1).mpr (by omega))

/-- **The return**, the result's tag written. -/
theorem at263 (hp : NativeRustcX64.Placed code k) (hP : NextPre S p n R m0) (hS : 128 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 263)) (h : Bs S m0 st.data) {n' t : Nat} (hc : Cp m0 p n' R st.data)
    (hq : NextPost n (bts m0.dmem p) n' t) (ho : WordAt st.data.dmem (reg m0 .rdi) 1 t) :
    Eventually (step1 Host.exe) (Goal S p n R m0) st := by
  refine h.walk hp hP hS [] (fun _ hr ↦ nomatch hr) [] w263 0 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, _, hpc1⟩ h1 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨h2, h3, h4⟩ := h.i.done (Os := outs m0) (Rs := []) hE hm h1 (by decide) hpc1
  refine .done _ ⟨h2, h3, h4, n', t, hq, (hc.leaf hE hm (by decide)).comps, ?_⟩
  have h0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  rw [← h0] at ho ⊢
  exact hE.wordKeep hm (r := 1) rfl (by decide) (by decide) ho

/-- **The return with a tag**, in CL. -/
theorem at261 (hp : NativeRustcX64.Placed code k) (hP : NextPre S p n R m0) (hS : 128 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 261)) (h : Bs S m0 st.data) {n' t : Nat} (hc : Cp m0 p n' R st.data)
    (hq : NextPost n (bts m0.dmem p) n' t) (hcx : (reg st.data .rcx).toNat % 256 = t) :
    Eventually (step1 Host.exe) (Goal S p n R m0) st := by
  refine h.walk hp hP hS [] (fun _ hr ↦ nomatch hr) [] w261 0 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, _, hpc1⟩ h1 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨h2, h3, h4⟩ := h.i.done (Os := outs m0) (Rs := []) hE hm h1 (by decide) hpc1
  refine .done _ ⟨h2, h3, h4, n', t, hq, (hc.leaf hE hm (by decide)).comps, ?_⟩
  have h0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  have v : ((Sym.un .trunc .W8 (.reg .rcx)).eval E).toNat = t := trunc_val (by rw [hE.regv]; exact hcx)
  have h5 := word_written hm (r := 1) (o := 0) (n := 1) (b := reg m0 .rdi) (sz := 56) (hE.at_ rfl) (by decide)
    (v := .un .trunc .W8 (.reg .rcx)) (by decide) (by rw [v, ← hcx]; exact Nat.mod_lt _ (by decide))
  rw [v, h0] at h5
  exact h5

/-- **The call of `parse_next_component_back`** on `self`, for a path longer than what does not count. -/
theorem parse_call (hC : ParseSpec S0) (hP : NextPre S p n R m0) (hS : 128 + S0 ≤ S) {st : MachineState} {E : Env}
    {i : Nat} (h : In S 128 (NextG m0) rs kp m0 st.data) (hc : Cp m0 p len R st.data) (hn : len ≤ n)
    (hsp : reg st.data .rsp = fr 128 m0) (hdi : reg st.data .rdi = fr 128 m0 + 16#64)
    (hsi : reg st.data .rsi = reg m0 .rsi) (hb : lbe 1 R len (bts m0.dmem p) < len)
    (hpc : Stop.Ok E k st (.call parseLabel i)) {Q : MachineState → Prop}
    (cont : ∀ st' c z t, st'.pc = Host.addrOf (k + i) → In S 128 (NextG m0) rs kp m0 st'.data →
      reg st'.data .rsp = fr 128 m0 + 8#64 → Saved st.data st'.data → Cp m0 p len R st'.data →
      LastComp len (lbe 1 R len (bts m0.dmem p)) (bts m0.dmem p) c z t →
      WordAt st'.data.dmem (fr 128 m0 + BitVec.ofNat 64 16) 8 z →
      WordAt st'.data.dmem (fr 128 m0 + BitVec.ofNat 64 24) 1 t →
      (∀ v, WordAt st.data.dmem (fr 128 m0 + BitVec.ofNat 64 8) 8 v →
        WordAt st'.data.dmem (fr 128 m0 + BitVec.ofNat 64 8) 8 v) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hS' : 128 ≤ S := Nat.le_trans (Nat.le_add_right 128 S0) hS
  have F' := fn hP hS'
  have hs := hP.stk
  have h0 : 0 < len := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have hq : Off S m0 p len := by
    have h1 := hP.path.part (o := 0) (k := len) (by omega) h0
    rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at h1
  have hbyte : ∀ j < len, bts st.data.dmem p j = bts m0.dmem p j := fun j hj ↦ by
    unfold bts bt
    rw [h.get F' hq hj (path_out hP j (by omega))]
  have hout := h.frameOff F' hsp hS (o := 16) (n := 32) (by decide) (by decide) (by decide)
  have e16 : fr 128 m0 + BitVec.ofNat 64 16 = reg st.data .rdi := hdi.symm
  have n16 := F'.at_ (o := 16) (by decide)
  have h1 := hs.1
  have h2 := hs.2.1
  -- The callee's result lies in this frame, so apart from what is off the stack.
  have sep : ∀ {a : BitVec 64} {N : Nat}, 0 < N → Off S m0 a N → Apart (reg st.data .rdi) 32 a N := fun {a N} hN ha ↦ by
    refine apart_of_off (by decide) hN (e16 ▸ hout).2.1 ha.2.1 fun j hj hin ↦ ?_
    obtain ⟨j', hj', he⟩ := inRange_off hin
    refine ha.2.2 j' hj' (he ▸ ?_)
    rw [← e16, addr_add, scratchRet_iff hs.1 hs.2.1, F'.at_ (by omega)]
    omega
  have hpre : ParsePre S0 p len 1 R st.data := by
    refine ⟨h.stack F' hsp hS, h.df, e16 ▸ hout, ?_, h.off F' hsp hS hq, ?_, sep h0 hq, ?_, hP.root, ?_⟩
    · rw [hsi]
      exact h.off F' hsp hS hP.self
    · rw [hsi]
      exact sep (by decide) hP.self
    · rw [hsi]
      exact hc.comps
    · rw [lbe_congr hbyte]
      exact hb
  refine Eventually.bind (Spec.apply (hC p len 1 R) hpc.1 hpre) fun st' ⟨h3, h4, h5, c, z, t, h6, h7, h8⟩ ↦ ?_
  have hG : ∀ v, InRange (reg st.data .rdi) 32 v →
      (rspOf m0).toNat - 128 + 16 ≤ v.toNat ∧ v.toNat < (rspOf m0).toNat - 128 + 48 := fun v hv ↦ by
    rw [Sym.inRange_iff (e16 ▸ hout).2.1, ← e16, n16] at hv
    omega
  have hrs : (rspOf st.data).toNat = (rspOf m0).toNat - 128 := (congrArg BitVec.toNat hsp).trans F'.fr_toNat
  have hstk : ∀ v, scratch st.data S0 v ∨ InRange (reg st.data .rdi) 32 v →
      scratchRet m0 S v ∧ (v.toNat < (rspOf m0).toNat - 128 ∨ (rspOf m0).toNat - 128 + 16 ≤ v.toNat) := fun v hv ↦ by
    rw [scratchRet_iff h1 h2]
    rcases hv with hv | hv
    · rw [scratch_iff (by omega)] at hv
      omega
    · have := hG v hv
      omega
  have keep : ∀ {o j v : Nat}, o + j ≤ 59 → WordAt st.data.dmem (reg m0 .rsi + BitVec.ofNat 64 o) j v →
      WordAt st'.data.dmem (reg m0 .rsi + BitVec.ofNat 64 o) j v := fun hj hw ↦
    hP.self.word h5.same (fun v hv ↦ (hstk v hv).1) hj hw
  have hlast : LastComp len (lbe 1 R len (bts m0.dmem p)) (bts m0.dmem p) c z t := by
    rw [lbe_congr hbyte] at h6
    exact h6.congr hbyte
  refine cont st' c z t (h3.trans hpc.2) (h.call F' hsp hS h5 (fun v hv ↦ .inl ?_) (fun _ h ↦ nomatch h))
    (h4.trans (congrArg (· + 8#64) hsp)) h5.saved
    ⟨keep (by decide) hc.ptr, keep (by decide) hc.len, keep (by decide) hc.front, keep (by decide) hc.root⟩ hlast
    (e16 ▸ h7) ?_ fun v hw ↦ ?_
  · have := hG v hv
    unfold Low
    omega
  · rw [show fr 128 m0 + BitVec.ofNat 64 24 = reg st.data .rdi + 8#64 by
      rw [← e16, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]]
    exact h8
  · have h9 := F'.at_ (o := 8) (by decide)
    refine word_kept h5.same (by omega) (fun v hv ↦ ?_) hw
    have := (hstk v hv).2
    omega

end

end

end ProverAsm.Runtime.Topo.PathBack.Next
