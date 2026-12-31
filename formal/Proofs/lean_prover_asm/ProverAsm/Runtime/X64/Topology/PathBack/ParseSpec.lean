module

public import ProverAsm.Runtime.X64.Topology.PathBack.Parse
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.ParseWalks

/-!
# `Components::parse_next_component_back`: the entry

The bytes that do not count (`lbe`): the root byte (`wEntry`, `rootBit`), or a first `.` (`dot`, for a path of one byte
and of more). `parse_spec` is the contract.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Parse

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.PathParseBack (code jumpTargets)

public section

section
variable [Host] {S k : Nat} {p : BitVec 64} {n F R : Nat} {m0 : MachineData}

/-- The states before the search: the registers and `self`. -/
structure Pre (S : Nat) (m0 m : MachineData) : Prop extends Regs S m0 m where
  rsi : reg m .rsi = reg m0 .rsi

omit [Host] in
/-- `self`'s words in the body. -/
theorem comps_at (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) {m : MachineData} (h : In S 8 (G m0) rs kp m0 m) :
    WordAt m.dmem (reg m0 .rsi) 8 p.toNat ∧ WordAt m.dmem (reg m0 .rsi + 8#64) 8 n := by
  have hG : ∀ i < 59, ¬ G m0 (reg m0 .rsi + BitVec.ofNat 64 i) := fun i hi ↦
    not_inRange_of_apart hP.self.2.1 hP.out.2.1 (Or.symm hP.sep) (Hrk.inRange_at hP.self.2.1 hi)
  have h0 := hP.self.part (o := 0) (k := 8) (by decide) (by decide)
  have h1 := h.word (fn hP hS) h0 (fun i hi ↦ by rw [addr_add]; exact hG _ (by omega))
    (by rw [show reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi from BitVec.add_zero _]; exact hP.comps.ptr)
  rw [show reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi from BitVec.add_zero _] at h1
  exact ⟨h1, h.word (fn hP hS) (hP.self.part (o := 8) (k := 8) (by decide) (by decide))
    (fun i hi ↦ by rw [addr_add]; exact hG _ (by omega)) hP.comps.len⟩

/-- **The start of the search**, from a leaf that loaded the path. -/
theorem start (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 27)) (h : Regs S m0 st.data) (h8 : reg st.data .r8 = p)
    (hdx : (reg st.data .rdx).toNat = n) (hax : (reg st.data .rax).toNat = lbe F R n (bts m0.dmem p))
    (hcx : reg st.data .rcx = p + reg st.data .rax) (hsi : reg st.data .rsi = 0#64)
    (h9 : reg st.data .r9 = -reg st.data .rax) (h11 : (reg st.data .r11).toNat = n) :
    Eventually (step1 Host.exe) (Goal S p n F R m0) st :=
  at27 hp hP hS n st hpc
    { i := h.i
      rsp := h.rsp
      rdi := h.rdi
      r8 := h8
      rdx := hdx
      rax := hax
      rcx := hcx.trans (congrArg (p + ·) (eq_ofNat hax))
      rsi := by rw [hsi]; rfl
      r9 := h9
      r11 := h11
      le := Nat.le_of_lt hP.body
      en := Nat.le_refl _
      nos := fun i h1 h2 ↦ absurd h1 (Nat.not_le.mpr h2) }

/-- What every walk to the search leaves, from its leaf. -/
theorem start_leaf (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) {st st1 : MachineState}
    (h : Pre S m0 st.data) {E : Env} {regs : List (BitVec 64 × Nat)} {fsz : Nat} (hE : EnvOf E st.data regs)
    (h0 : regs[0]? = some (fr 8 m0, fsz)) {q sz : Nat} (hq : regs[q]? = some (reg m0 .rsi, sz)) {L : SState}
    (hm : Match E L st1.data) (h1 : In S 8 (G m0) rs kp m0 st1.data) (hpc : st1.pc = Host.addrOf (k + 27)) {v : Sym}
    (hv : (v.eval E).toNat = lbe F R n (bts m0.dmem p)) (q1 : L.reg .rsp = some (.ptr 0 0))
    (q2 : L.reg .rdi = some (.reg .rdi)) (q3 : L.reg .r8 = some (.load q 0 8)) (q4 : L.reg .rdx = some (.load q 8 8))
    (q5 : L.reg .rax = some v) (q6 : L.reg .rcx = some (.bin .add .W64 (.load q 0 8) v))
    (q7 : L.reg .rsi = some (.lit 0)) (q8 : L.reg .r9 = some (.un .neg .W64 v))
    (q9 : L.reg .r11 = some (.load q 8 8)) : Eventually (step1 Host.exe) (Goal S p n F R m0) st1 := by
  obtain ⟨hc1, hc2⟩ := comps_at hP hS h.i
  have w0 : (Sym.load q 0 8).eval E = p := by
    rw [hE.load hq (v := p.toNat) (by
      rw [show reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi from BitVec.add_zero _]; exact hc1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have w8 : ((Sym.load q 8 8).eval E).toNat = n := hE.loadN hq hc2 (n_lt hP)
  have hax : reg st1.data .rax = v.eval E := hm.regs .rax _ q5
  refine start hp hP hS hpc ⟨h1, hE.ptrR hm h0 q1, (hE.keepR hm q2).trans h.rdi⟩ ((hm.regs .r8 _ q3).trans w0)
    ?_ (by rw [hax]; exact hv) ?_ (hm.regs .rsi _ q7) ?_ ?_
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ q4]
    exact w8
  · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ q6, add64, w0, hax]
  · rw [show reg st1.data .r9 = _ from hm.regs .r9 _ q8, hax]
    show ext .W64 (-low .W64 (v.eval E)) = _
    rw [low_W64, ext_W64]
  · rw [show reg st1.data .r11 = _ from hm.regs .r11 _ q9]
    exact w8

/-- **The test of a first `.`**, in a path without a root whose front is at the start. -/
theorem dot (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) (hF : F < 2) (hR : R = 0)
    {st : MachineState} (h : Pre S m0 st.data) (hdx : reg st.data .rdx = p) (hcx : (reg st.data .rcx).toNat = 0)
    (hpc : n = 1 ∧ st.pc = Host.addrOf (k + 64) ∨ 1 < n ∧ st.pc = Host.addrOf (k + 81)) :
    Eventually (step1 Host.exe) (Goal S p n F R m0) st := by
  have hn := n_lt hP
  have hbody := hP.body
  have hl : lbe F R n (bts m0.dmem p) =
      if 0 < n ∧ bts m0.dmem p 0 = 46 ∧ (n = 1 ∨ bts m0.dmem p 1 = 47) then 1 else 0 := by
    unfold lbe
    rw [ite_eq_left hF, ite_eq_left hR]
  have hp0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero _
  obtain ⟨hc1, hc2⟩ := comps_at hP hS h.i
  -- The regions of the two walks.
  have regs : ∀ z, 0 < z → z ≤ n → ∀ r ∈ [] ++ [(reg m0 .rsi, 59), (p, z)], Off S m0 r.1 r.2 ∧ 0 < r.2 :=
    fun z hz hzn r hr ↦ by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hP.self, Nat.succ_pos _⟩
      · have h2 := hP.path.part (o := 0) (k := z) (by omega) hz
        rw [hp0] at h2
        exact ⟨h2, hz⟩
  have rg : ∀ z E, EnvOf E st.data (regsOf 8 m0 [] [(reg m0 .rsi, 59), (p, z)]) →
      AllOf (fun q : Reg64 × Sym ↦ st.data.regs.get64 q.1 = q.2.eval E)
        [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0)] := fun z E hE ↦
    ⟨h.rsp.trans (hE.ptr0 (r := 0) rfl).symm, h.rsi.trans (hE.ptr0 (r := 1) rfl).symm,
      hdx.trans (hE.ptr0 (r := 2) rfl).symm, trivial⟩
  have byte : ∀ z E, EnvOf E st.data (regsOf 8 m0 [] [(reg m0 .rsi, 59), (p, z)]) → ∀ o, o < n →
      ((Sym.load 2 o 1).eval E).toNat = bts m0.dmem p o := fun z E hE o ho ↦ by
    have h2 := h.i.pathByte (fn hP hS) hP.path (path_off hP) hE (r := 2) (i := 0) (o := o) (sz := z)
      (by rw [hp0]; rfl) (by omega)
    rwa [Nat.zero_add] at h2
  have cx : ∀ z E, EnvOf E st.data (regsOf 8 m0 [] [(reg m0 .rsi, 59), (p, z)]) →
      ((Sym.reg .rcx).eval E).toNat = 0 ∧ ((Sym.bin .add .W64 (.reg .rcx) (.lit 1)).eval E).toNat = 1 := fun z E hE ↦ by
    have h2 : ((Sym.reg .rcx).eval E).toNat = 0 := hE.regN hcx
    exact ⟨h2, add_val h2 (lit_toNat (by decide)) (by decide)⟩
  have len : ∀ z E, EnvOf E st.data (regsOf 8 m0 [] [(reg m0 .rsi, 59), (p, z)]) →
      ((Sym.load 1 8 8).eval E).toNat = n := fun z E hE ↦ hE.loadN (r := 1) rfl hc2 hn
  rcases hpc with ⟨h1, hpc⟩ | ⟨h1, hpc⟩
  · refine h.i.walk hp (fn hP hS) [] [(reg m0 .rsi, 59), (p, 1)] (regs 1 Nat.one_pos (by omega)) .nil
      (fun _ hw ↦ nomatch hw) wa64 0 [] (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc (rg 1) (fun _ _ ↦ trivial)
      (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc3, hpc1⟩ h2 hs ↦ ?_
    have e0 := ne_val (env := E) (w := .W8) (a := .load 2 0 1) (b := .lit 46)
      (w8 (byte 1 E hE 0 (by omega)) (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have e1 := above_val (env := E) (w := .W64) (w64 (cx 1 E hE).1) (w64 (len 1 E hE))
    have e2 := above_val (env := E) (w := .W64) (w64 (cx 1 E hE).2) (w64 (len 1 E hE))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl
    · exact absurd (of_decide_eq_true (e1.symm.trans hc3.1)) (by omega)
    · have h3 := of_decide_eq_true (e0.symm.trans hc3.2.1)
      refine start_leaf hp hP hS h hE rfl (q := 1) rfl hm h2 hpc1
        (v := .reg .rcx) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [(cx 1 E hE).1, hl, ite_eq_right fun h4 ↦ h3 h4.2.1]
    · exact absurd (of_decide_eq_true (e2.symm.trans hc3.1)) (by omega)
    · have h3 := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc3.2.1))
      refine start_leaf hp hP hS h hE rfl (q := 1) rfl hm h2 hpc1 (v := .bin .add .W64 (.reg .rcx) (.lit 1)) ?_
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [(cx 1 E hE).2, hl, ite_eq_left ⟨by omega, h3, .inl h1⟩]
  · refine h.i.walk hp (fn hP hS) [] [(reg m0 .rsi, 59), (p, 2)] (regs 2 Nat.two_pos (by omega)) .nil
      (fun _ hw ↦ nomatch hw) w81 0 [] (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc (rg 2) (fun _ _ ↦ trivial)
      (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc3, hpc1⟩ h2 hs ↦ ?_
    have e0 := ne_val (env := E) (w := .W8) (a := .load 2 0 1) (b := .lit 46)
      (w8 (byte 2 E hE 0 (by omega)) (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have e3 := ne_val (env := E) (w := .W8) (a := .load 2 1 1) (b := .lit 47)
      (w8 (byte 2 E hE 1 (by omega)) (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have e1 := above_val (env := E) (w := .W64) (w64 (cx 2 E hE).1) (w64 (len 2 E hE))
    have e2 := above_val (env := E) (w := .W64) (w64 (cx 2 E hE).2) (w64 (len 2 E hE))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (of_decide_eq_true (e1.symm.trans hc3.1)) (by omega)
    · have h3 := of_decide_eq_true (e0.symm.trans hc3.2.1)
      refine start_leaf hp hP hS h hE rfl (q := 1) rfl hm h2 hpc1
        (v := .reg .rcx) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [(cx 2 E hE).1, hl, ite_eq_right fun h4 ↦ h3 h4.2.1]
    · exact absurd (of_decide_eq_true (e1.symm.trans hc3.1)) (by omega)
    · have h3 := of_decide_eq_true (e3.symm.trans hc3.2.1)
      refine start_leaf hp hP hS h hE rfl (q := 1) rfl hm h2 hpc1
        (v := .reg .rcx) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [(cx 2 E hE).1, hl, ite_eq_right fun h4 ↦ h4.2.2.elim (by omega) h3]
    · exact absurd (of_decide_eq_true (e2.symm.trans hc3.1)) (by omega)
    · have h3 := Classical.not_not.mp (of_decide_eq_false (e3.symm.trans hc3.2.1))
      have h4 := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc3.2.2.1))
      refine start_leaf hp hP hS h hE rfl (q := 1) rfl hm h2 hpc1 (v := .bin .add .W64 (.reg .rcx) (.lit 1)) ?_
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [(cx 2 E hE).2, hl, ite_eq_left ⟨by omega, h4, .inr h3⟩]

/-- **After the root byte.** -/
theorem at9 (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) (hF : F < 256) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 9)) (h : Pre S m0 st.data) (hdx : (reg st.data .rdx).toNat = F)
    (hax : (reg st.data .rax).toNat = R) (hcx : (reg st.data .rcx).toNat = (if F < 2 then 1 else 0) * R) :
    Eventually (step1 Host.exe) (Goal S p n F R m0) st := by
  have hn := n_lt hP
  have hbody := hP.body
  have hR := hP.root
  obtain ⟨hw1, hw2⟩ := comps_at hP hS h.i
  refine h.i.walk hp (fn hP hS) [(reg m0 .rdi, 32)] [(reg m0 .rsi, 59)] (fun r hr ↦ ?_) (List.pairwise_singleton _ _)
    (fun w hw r hr ↦ ?_) w9 0 [] (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun E hE ↦ ⟨h.rsp.trans (hE.ptr0 (r := 0) rfl).symm, h.rsi.trans (hE.ptr0 (r := 2) rfl).symm, trivial⟩)
    (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil)
    fun lf hlf E st1 hE ⟨hm, hc3, hpc1⟩ h2 hs ↦ ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hP.out, Nat.succ_pos _⟩
    · exact ⟨hP.self, Nat.succ_pos _⟩
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    exact hP.sep
  have vdx : ((Sym.reg .rdx).eval E).toNat = F := hE.regN hdx
  have vax : ((Sym.reg .rax).eval E).toNat = R := hE.regN hax
  have vcx : ((Sym.reg .rcx).eval E).toNat = (if F < 2 then 1 else 0) * R := hE.regN hcx
  have vn : ((Sym.load 2 8 8).eval E).toNat = n := hE.loadN (r := 2) rfl hw2 hn
  have e1 := above_val (env := E) (w := .W8) (b := .lit 1) (w8 vdx hF) (w8 (lit_toNat (by decide)) (by decide))
  have e2 := eq_val (env := E) (w := .W8) (b := .lit 0) (and_one vax hR) (w8 (lit_toNat (by decide)) (by decide))
  have e3 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vn)) (w64 (lit_toNat (by decide)))
  have e4 := ne_val (env := E) (w := .W64) (b := .lit 1) (w64 vn) (w64 (lit_toNat (by decide)))
  have e5 := above_val (env := E) (w := .W64) (w64 vcx) (w64 vn)
  have hr : Regs S m0 st1.data → reg st1.data .rsi = reg m0 .rsi → Pre S m0 st1.data := fun a b ↦ ⟨a, b⟩
  have h64 : ((Sym.load 2 0 8).eval E) = p := by
    rw [hE.load (r := 2) rfl (v := p.toNat) (by
      rw [show reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi from BitVec.add_zero _]; exact hw1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- The front is past the root.
    have h3 := of_decide_eq_true (e1.symm.trans hc3.2.1)
    have h4 := of_decide_eq_true (e5.symm.trans hc3.1)
    rw [ite_eq_right (by omega)] at h4
    omega
  · have h3 := of_decide_eq_true (e1.symm.trans hc3.2.1)
    refine start_leaf hp hP hS h hE rfl (q := 2) rfl hm h2 hpc1 (v := .reg .rcx) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [vcx, ite_eq_right (by omega), Nat.zero_mul]
    unfold lbe
    rw [ite_eq_right (by omega)]
  · have h3 := of_decide_eq_true (e3.symm.trans hc3.2.1)
    omega
  · have h3 := of_decide_eq_true (e3.symm.trans hc3.2.1)
    omega
  · -- No root, two bytes or more.
    have h3 := of_decide_eq_true (e4.symm.trans hc3.1)
    have h4 := of_decide_eq_false (e3.symm.trans hc3.2.1)
    have h5 := of_decide_eq_true (e2.symm.trans hc3.2.2.1)
    have h6 := of_decide_eq_false (e1.symm.trans hc3.2.2.2.1)
    refine dot hp hP hS (by omega) h5 (hr ⟨h2, hE.ptrR hm (r := 0) rfl rfl, (hE.keepR hm rfl).trans h.rdi⟩
      (hE.ptrR hm (r := 2) rfl rfl)) ((hm.regs .rdx _ rfl).trans h64) ?_ (.inr ⟨by omega, hpc1⟩)
    exact hE.keepN hm rfl (hcx.trans (by rw [h5, Nat.mul_zero]))
  · -- No root, one byte.
    have h3 := Classical.not_not.mp (of_decide_eq_false (e4.symm.trans hc3.1))
    have h5 := of_decide_eq_true (e2.symm.trans hc3.2.2.1)
    have h6 := of_decide_eq_false (e1.symm.trans hc3.2.2.2.1)
    refine dot hp hP hS (by omega) h5 (hr ⟨h2, hE.ptrR hm (r := 0) rfl rfl, (hE.keepR hm rfl).trans h.rdi⟩
      (hE.ptrR hm (r := 2) rfl rfl)) ((hm.regs .rdx _ rfl).trans h64) ?_ (.inl ⟨h3, hpc1⟩)
    exact hE.keepN hm rfl (hcx.trans (by rw [h5, Nat.mul_zero]))
  · -- A root.
    have h3 := of_decide_eq_false (e2.symm.trans hc3.2.1)
    have h4 := of_decide_eq_false (e1.symm.trans hc3.2.2.1)
    have h5 := of_decide_eq_true (e5.symm.trans hc3.1)
    unfold lbe at hbody
    rw [ite_eq_left (by omega), ite_eq_right h3] at hbody
    rw [ite_eq_left (by omega)] at h5
    omega
  · have h3 := of_decide_eq_false (e2.symm.trans hc3.2.1)
    have h4 := of_decide_eq_false (e1.symm.trans hc3.2.2.1)
    refine start_leaf hp hP hS h hE rfl (q := 2) rfl hm h2 hpc1 (v := .reg .rcx) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [vcx, ite_eq_left (by omega), Nat.one_mul]
    unfold lbe
    rw [ite_eq_left (by omega), ite_eq_right h3]
    omega

/-- Whether the front is not past the root, as the code computes it. -/
def frontBit : Sym := .ite (.cmp .ult .W8 (.un (.zext .W8) .W32 (.load 2 56 1)) (.lit 2)) (.lit 1) (.lit 0)

/-- **The function's run.** -/
theorem run_ok (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) :
    Eventually (step1 Host.exe) (Goal S p n F R m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hF : F < 256 := by
    rw [← hP.comps.front.2]
    exact wordOf_lt_pow _ _ 1
  have hR := hP.root
  refine (In.start (kp := kp) (fn0 hP hS) hP.df).walk hp (fn0 hP hS) (st := ⟨m0, Host.addrOf (k + 0)⟩)
    [(reg m0 .rdi, 32)]
    [(reg m0 .rsi, 59)] (fun r hr ↦ ?_) (List.pairwise_singleton _ _) (fun w hw r hr ↦ ?_) wEntry 0 [] (by decide)
    ⟨rfl, rfl, rfl, trivial⟩ rfl rfl (fun E hE ↦ ⟨?_, (hE.ptr0 (r := 2) rfl).symm, trivial⟩)
    (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil)
    fun lf hlf E st1 hE ⟨hm, hc3, hpc1⟩ h2 hs ↦ ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hP.out, Nat.succ_pos _⟩
    · exact ⟨hP.self, Nat.succ_pos _⟩
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    exact hP.sep
  · exact fr_top.symm.trans (hE.ptr (r := 0) (o := 8) rfl rfl).symm
  rw [List.mem_singleton] at hlf
  subst hlf
  have vF : ((Sym.load 2 56 1).eval E).toNat = F := hE.loadN (r := 2) rfl hP.comps.front (Nat.lt_trans hF (by decide))
  have vR : ((Sym.load 2 58 1).eval E).toNat = R :=
    hE.loadN (r := 2) rfl hP.comps.root (Nat.lt_of_le_of_lt hR (by decide))
  have vF' := zext_val vF hF
  have vR' := zext_val vR (Nat.lt_of_le_of_lt hR (by decide))
  have hbit : frontBit.eval E = BitVec.ofNat 64 (if F < 2 then 1 else 0) := by
    show (if (SBool.cmp .ult .W8 (.un (.zext .W8) .W32 (.load 2 56 1)) (.lit 2)).eval E = true then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0) = _
    rw [ult_val (y := 2) (w8 vF' hF) (w8 (lit_toNat (by decide)) (by decide))]
    by_cases h3 : F < 2
    · rw [ite_eq_left (decide_eq_true h3), ite_eq_left h3]
    · rw [ite_eq_right (by rw [decide_eq_false h3]; decide), ite_eq_right h3]
  have h3 : In S 8 (G m0) rs kp m0 st1.data := h2.save (saves_written hE hm (rs := rs) (by decide) (by decide))
  refine at9 hp hP hS hF hpc1 ⟨⟨h3, hE.ptrR hm (r := 0) rfl rfl, hE.keepR hm rfl⟩, hE.ptrR hm (r := 2) rfl rfl⟩ ?_ ?_ ?_
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rfl]
    exact vF'
  · rw [show reg st1.data .rax = _ from hm.regs .rax _ rfl]
    exact vR'
  · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rfl]
    show (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 ((Sym.reg .rcx).eval E)
      (frontBit.eval E)) (BinOp.apply .and .W8 (BinOp.apply .merge .W8 ((Sym.reg .rcx).eval E) (frontBit.eval E))
        ((Sym.un (.zext .W8) .W32 (.load 2 58 1)).eval E)))).toNat = _
    rw [hbit, eq_ofNat vR']
    exact rootBit _ (by split <;> decide) hR

end

/-- **`Components::parse_next_component_back` meets its contract.** -/
theorem parse_spec [Host] {k S : Nat} (hp : NativeRustcX64.Placed code k) (hS : 8 ≤ S) : ParseSpec S := by
  intro p n F R m0 hP
  rw [show Kraken.label! parseLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact run_ok hp hP hS

end

end ProverAsm.Runtime.Topo.PathBack.Parse
