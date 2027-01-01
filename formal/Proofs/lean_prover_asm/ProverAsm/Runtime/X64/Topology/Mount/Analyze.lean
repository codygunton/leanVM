module

public import ProverAsm.Runtime.X64.Topology.Mount.Found
public import ProverAsm.Runtime.X64.Topology.Mount.Read
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: a line is checked, trimmed and searched

From `310`, `std::io::read_line`'s end: `from_utf8` on the line (`An.utf8`), an error is dropped and the result is none
(`at717`), so it is at the end of the file; else the line is trimmed (`at316`) and searched (`at343_end`).
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.Shim (utf8WidthLabel utf8WidthBytes)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The registers at `310`: the line's length, whether reading failed, the length or the error, the chunk's end. -/
abbrev rgU (n : Nat) (a b x : BitVec 64) : List (Reg64 × BitVec 64) :=
  [(.r12, BitVec.ofNat 64 n), (.r13, a), (.r14, b), (.rbx, x)]

end

public section

/-- The kernel's lines start and end with ink. -/
theorem line_ink {l : List UInt8} (h : LineOk l) : (∃ b ∈ l.head?, Ink b) ∧ ∃ b ∈ l.getLast?, Ink b := by
  obtain ⟨⟨b, hb, h1, h2⟩, x, hx, h3, h4⟩ := h
  rw [UInt8.le_iff_toNat_le] at h1 h2
  rw [UInt8.lt_iff_toNat_lt] at h3 h4
  have e1 : (48 : UInt8).toNat = 48 := rfl
  have e2 : (57 : UInt8).toNat = 57 := rfl
  have e3 : (32 : UInt8).toNat = 32 := rfl
  have e4 : (127 : UInt8).toNat = 127 := rfl
  unfold Ink
  exact ⟨⟨b, hb, by omega, by omega, by omega⟩, x, hx, by omega, by omega, by omega⟩

/-- A part of a text in memory. -/
theorem part_at {d : DataMem} {p : BitVec 64} {T : List UInt8} (h : BytesAt d (p + BitVec.ofNat 64 0) T) {a n : Nat}
    (hn : a + n ≤ T.length) : (part T a (a + n)).length = n ∧ BytesAt d (p + BitVec.ofNat 64 a) (part T a (a + n)) := by
  have hl : (part T a (a + n)).length = n := by
    rw [part, List.length_take, List.length_drop]
    omega
  refine ⟨hl, fun j hj ↦ ?_⟩
  have h1 := h (a + j) (by omega)
  rw [addr_add, Nat.zero_add] at h1
  rw [addr_add, h1]
  simp only [part, List.getElem_take, List.getElem_drop]

/-- Trimming a line leaves the kernel's line. -/
theorem trim_good {d : DataMem} {p : BitVec 64} {T l : List UInt8} {i n : Nat} (hd : BytesAt d (p + BitVec.ofNat 64 0)
    T)
    (hT : T = l ∨ T = l ++ [10]) (hl : l ≠ [] → LineOk l ∧ Good l) (h0 : T ≠ []) (hi : i + n ≤ T.length)
    (hlt : T.length < 2 ^ 64) (h : TrimLine d p T.length (p + BitVec.ofNat 64 i) n) : Good (part T i (i + n)) := by
  have hpl := (part_at hd hi).1
  by_cases hln : l = []
  · subst hln
    refine good_short ?_
    rcases hT with rfl | rfl
    · exact absurd rfl h0
    · have : ([] ++ [10] : List UInt8).length = 1 := rfl
      omega
  · obtain ⟨h1, h2⟩ := hl hln
    obtain ⟨i1, i2⟩ := line_ink h1
    have hpre : BytesAt d p l := fun j hj ↦ by
      have hjT : j < T.length := by
        rcases hT with rfl | rfl
        · exact hj
        · rw [List.length_append]; omega
      have h3 := hd j hjT
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
      rw [h3]
      rcases hT with rfl | rfl
      · rfl
      · rw [List.getElem_append_left hj]
    obtain ⟨h3, h4⟩ := h l i1 i2 hpre (by
      rcases hT with rfl | rfl
      · exact .inl rfl
      · refine .inr ⟨by rw [List.length_append]; rfl, ?_⟩
        have h3 := hd l.length (by rw [List.length_append]; exact Nat.lt_succ_self _)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
        rw [h3, List.getElem_append_right (Nat.le_refl _)]
        simp)
    have h5 : i = 0 := by
      have h6 : BitVec.ofNat 64 i = 0#64 := BitVec.add_right_eq_self.mp h3
      exact ofNat_inj' h6 (by omega) (by decide)
    subst h5 h4
    have h6 : part T 0 (0 + l.length) = l := by
      rw [part, List.drop_zero, Nat.zero_add, Nat.sub_zero]
      rcases hT with rfl | rfl
      · exact List.take_length
      · exact List.take_left
    rw [h6]
    exact h2

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {T : List UInt8}
  {ex : List (Nat × BitVec 64)} {rg : List (Reg64 × BitVec 64)} {st : MachineState}

/-- **`from_utf8`** on the line; its result is at `8` in the frame, the tag first. -/
theorem An.utf8 (h : An M S σ0 R m0 0 σ w ex rg 0 T st.data) (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok)
    (hT : T.length ≤ w.cap) (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel ∧
      retOf st.data = Host.addrOf (k + j)) (hdi : reg st.data .rdi = fb m0 + BitVec.ofNat 64 8)
    (hsi : reg st.data .rsi = w.p) (hdx : reg st.data .rdx = BitVec.ofNat 64 T.length)
    (hks : keptOk (ex ++ core m0 w) = true) (hf : freeOf (ex ++ core m0 w) 8 24 = true)
    (hg : (rg.all fun q ↦ calleeSaved q.1) = true)
    (cont : ∀ st' f, st'.pc = Host.addrOf (k + j) → An M S σ0 R m0 8 σ w ((8, f) :: ex) rg 0 T st'.data →
      (f = 0#64 → ∃ cs : List Char, T = cs.flatMap String.utf8EncodeChar) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have hP := h.fm.blk_lt An.memP
  have hok := h.ok c.he c.hS
  have hst : StackOk st.data S0 := hok.1.1.1
  have h5 := hst.1
  have h6 := hst.2.1
  have hsn : NoWrap (rspOf st.data - BitVec.ofNat 64 S0) (S0 + 8) := by
    unfold NoWrap
    rw [toNat_sub_of_le h5]
    omega
  have ho := (h.fm.outOk c.he c.hS (o := 8) (n := 24) (by decide) (by decide) (by decide)).1
  have ht := h.text
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ht
  have hcb := h.fm.blkCb c.he c.hS An.memP (o := 0) (k := w.cap) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hcb
  have hap : Apart w.p w.cap (rspOf st.data - BitVec.ofNat 64 S0) (S0 + 8) :=
    apart_of_off hP.2.1 (Nat.succ_pos _) hcb.2.1 hsn fun y hy ↦ (hcb.2.2 y hy).2
  have hr : ((Kraken.label! utf8WidthLabel).toBitVec, 256) ∈ topoImageReads :=
    callee_img (l := utf8WidthLabel) (by decide +kernel)
  have hl : utf8WidthBytes.length = 256 := by decide +kernel
  have hu := h.fm.cb c.he c.hS (c.he.img_cb hr)
  have hub : BytesAt st.data.dmem (Kraken.label! utf8WidthLabel).toBitVec utf8WidthBytes :=
    c.he.img_bytes h.fm.body hr (Nat.le_of_eq hl) c.he.img.2.2.2.2.2.2.2.2.2.2.1
  refine Eventually.bind (Spec.apply (c.hD.utf8 T) hpc.1 ⟨h.fm.fr.df, hst, c.h24, ?_, ?_, ?_, by rw [hsi]; exact ht,
    by rw [hdx, nlit (by omega)], by omega, ?_, fun _ ↦ ?_, fun t htm ↦ ?_⟩) fun st2 ⟨p1, p2, q1, q2, q3, _, q4, _⟩ ↦ ?_
  · show Mapped _ (reg st.data .rdi) 24
    rw [hdi]; exact ho.1.1
  · show NoWrap (reg st.data .rdi) 24
    rw [hdi]; exact ho.1.2.1
  · show Apart (reg st.data .rdi) 24 _ _
    rw [hdi]
    exact apart_of_off (by decide) (Nat.succ_pos _) ho.1.2.1 hsn fun y hy ↦ (ho.1.2.2 y hy).2
  · rw [hsi]
    unfold NoWrap
    omega
  · rw [hsi]
    unfold Apart at hap ⊢
    omega
  · rw [List.mem_singleton] at htm
    subst htm
    refine ⟨⟨hub, ?_⟩, ?_⟩
    · show _ % ProverAsm.Statement.tableAlign utf8WidthLabel = 0
      rw [show ProverAsm.Statement.tableAlign utf8WidthLabel = 1 by decide +kernel]
      exact Nat.mod_one _
    · show ProverAsm.Statement.BufAt st.data S0 (Kraken.label! utf8WidthLabel).toBitVec utf8WidthBytes.length
      rw [hl]
      exact ⟨hu.1, hu.2.1, apart_of_off (Nat.succ_pos 255) (Nat.succ_pos _) hu.2.1 hsn fun y hy ↦ (hu.2.2 y hy).2⟩
  have hG : ∀ q, fbs m0 8 24 q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ by
    obtain ⟨y, hy, rfl⟩ := inRange_off hq
    exact ⟨ho.1.1 y hy, (ho.1.2.2 y hy).1⟩
  have ef := eff_writes (rt := M.with w.fd w.bs) (G := fbs m0 8 24) hok.1 q1 (fun q hq ↦ q3 q fun hq' ↦ hq (hq'.elim
    (fun h ↦ .inr (by
      have h : InRange (reg st.data .rdi) 24 q := h
      rwa [hdi] at h)) .inl)) q2 hG ho.2
  obtain ⟨h1, h2⟩ := h.callF c.he c.hS hw (by omega) hpc.2 p1 p2 (a := 8) (n := 24) ef (ex' := ex) (fun _ h ↦ h) hks
    (by decide) (by decide) hf hg
  obtain ⟨f, hf8⟩ := h2.fm.anyWord c.he c.hS' (o := 8) (by decide)
  refine cont st2 f h1 (h2.add hf8) fun hf0 ↦ utf8_chars (q4.mp ?_)
  show wordOf st2.data.dmem (reg st.data .rdi + BitVec.ofNat 64 (8 * 0)) 8 = 0
  rw [hdi, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hf8.2, hf0]
  rfl

/-- **From `717`**: the error at RAX is dropped, the result is none. -/
theorem at717 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap)
    (h : An M S σ0 R m0 8 σ w ex rg 0 T st.data) (hax : IoErrOk (reg st.data .rax))
    (hpc : st.pc = Host.addrOf (k + 717)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st :=
  have hT0 : 0 + T.length ≤ w.cap := by omega
  Fm.step0 (ex' := core m0 w) (j := 0) c.hp w717 c.he c.hS' h.fm hpc rfl [] (by decide +kernel) rfl
    (fun _ h ↦ List.mem_append_right _ h) rfl
    ⟨fun _ l ↦ (h.leaf (ex' := []) hw hT0 l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc,
      fun _ l ↦ (h.leaf (ex' := []) hw hT0 l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc,
      fun _ l ↦ absurd (boxed l.hc.2.1 l.hc.1) hax, trivial⟩

/-- **From `326`**: the trimmed line `T'`, `n` bytes from `i`, is searched. -/
theorem at326 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap) {i n : Nat}
    (hi : i + n ≤ T.length) (hg : Good (part T i (i + n)))
    (h : An M S σ0 R m0 8 σ w [(576, BitVec.ofNat 64 w.P)] [(.rbx, BitVec.ofNat 64 (w.P + w.C.length))] 0 T st.data)
    (hax : reg st.data .rax = w.p + BitVec.ofNat 64 i) (hdx : reg st.data .rdx = BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 326)) (back : ∀ i T', i + T'.length ≤ w.cap → BackTo M S k σ0 R m0 σ w i T') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  refine Fm.step0 (j := 0) c.hp w326 c.he c.hS' h.fm hpc rfl [(0, 8, 40), (0, 48, 74)] (by decide +kernel) rfl
    (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  have h1 := h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h
  obtain ⟨hl, htx⟩ := part_at h1.text hi
  obtain ⟨y, y1⟩ := h1.fm.anyWord c.he c.hS' (o := 40) (by decide)
  obtain ⟨g, g1⟩ := h1.fm.anyWord c.he c.hS' (o := 64) (by decide)
  obtain ⟨x, x1⟩ := h1.fm.anyWord c.he c.hS' (o := 72) (by decide)
  have g2 := word_written l.hm (r := 0) (o := 64) (n := 1) (b := fb m0) (sz := fsz + 8) rfl (by decide) (v := .lit 1)
    (by decide +kernel) (show (BitVec.ofNat 64 1).toNat < 256 ^ 1 by decide)
  have x2 := word_written l.hm (r := 0) (o := 72) (n := 2) (b := fb m0) (sz := fsz + 8) rfl (by decide) (v := .lit 1)
    (by decide +kernel) (show (BitVec.ofNat 64 1).toNat < 256 ^ 2 by decide)
  have key : ∀ {a : BitVec 64} {v : BitVec 64} {u n z : Nat}, WordAt st1.data.dmem a 8 v.toNat → WordAt st1.data.dmem a
      n u →
      z < n → z < 8 → v.toNat / 256 ^ z % 256 = u / 256 ^ z % 256 := fun hv hu hz hz' ↦ by
    have h2 := congrArg UInt8.toNat (Option.some.inj ((hv.byte hz').symm.trans (hu.byte hz)))
    rwa [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at h2
  have g3 : g.toNat / 256 ^ 0 % 256 = 1 := (key (z := 0) g1 g2 (by decide) (by decide)).trans
    (show (BitVec.ofNat 64 1).toNat / 256 ^ 0 % 256 = 1 by decide)
  have x3 : x.toNat / 256 ^ 0 % 256 = 1 := (key (z := 0) x1 x2 (by decide) (by decide)).trans
    (show (BitVec.ofNat 64 1).toNat / 256 ^ 0 % 256 = 1 by decide)
  have x4 : x.toNat / 256 ^ 1 % 256 = 0 := (key (z := 1) x1 x2 (by decide) (by decide)).trans
    (show (BitVec.ofNat 64 1).toNat / 256 ^ 1 % 256 = 0 by decide)
  rw [Nat.pow_zero, Nat.div_one] at g3 x3
  rw [Nat.pow_one] at x4
  have hn : BitVec.ofNat 64 n = BitVec.ofNat 64 (part T i (i + n)).length := by rw [hl]
  have h2 := ((((((((((h1.retext htx).addReg (r := .r12) ((l.hm.regs .r12 _ rfl).trans (hdx.trans hn))).add x1).add
    g1).add y1).add (l.word 56 (.lit 137438953504) (x := BitVec.ofNat 64 137438953504) (by decide) rfl rfl)).add
    (l.word 48 (.reg .rdx) (by decide) rfl (hdx.trans hn))).add (l.word 32 (.reg .rdx) (by decide) rfl
    (hdx.trans hn))).add (l.word 24 (.reg .rax) (by decide) rfl hax)).add
    (l.word 16 (.reg .rdx) (by decide) rfl (hdx.trans hn))).add
    (l.word 8 (.lit 0) (x := BitVec.ofNat 64 0) (by decide) rfl rfl)
  refine at343_end c hw (T := part T i (i + n)) (i := i) (y := y) (x := BitVec.ofNat 64 137438953504) (g := g) (h' := x)
    (by omega) hg ⟨by decide, g3, by omega⟩ (h2.sub (fun q hq ↦ ?_) (by simp)) ((l.hm.regs .r11 _ rfl).trans hax)
    (l.hm.regs .rax _ rfl) l.pc (back i _ (by omega))
  simp only [exF, spw, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **From `316`**: `f` is `from_utf8`'s tag, `a`'s low byte whether reading failed. -/
theorem at316 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap) {a b x f P : BitVec 64}
    (hab : a.setWidth 8 ≠ 0#8 → IoErrOk b) (hf : f = 0#64 → ∃ cs : List Char, T = cs.flatMap String.utf8EncodeChar)
    (h : An M S σ0 R m0 8 σ w [(8, f), (576, P)] (rgU T.length a b x) 0 T st.data)
    (hpc : st.pc = Host.addrOf (k + 316))
    (go : a.setWidth 8 = 0#8 → P = BitVec.ofNat 64 w.P ∧ b = BitVec.ofNat 64 T.length ∧
      x = BitVec.ofNat 64 (w.P + w.C.length) ∧
      ∃ l, (T = l ∨ T = l ++ [10]) ∧ (l ≠ [] → LineOk l ∧ Good l))
    (back : ∀ i T', T ≠ [] → a.setWidth 8 = 0#8 → i + T'.length ≤ w.cap → BackTo M S k σ0 R m0 σ w i T') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  have hcap := h.cap_lt
  have e13 : reg st.data .r13 = a := h.rv (r := .r13) (by simp)
  have e14 : reg st.data .r14 = b := h.rv (r := .r14) (by simp)
  have e12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have e8 : ∀ ret, (Sym.load 0 8 8).eval (fenv m0 [] [] st.data ret) = f := fun ret ↦ h.load (by simp)
  have h54 : IoErrOk (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.54").toBitVec := by
    unfold IoErrOk
    rw [c.he.img.2.2.2.2.2.2.1 _ (by simp [topoMessages])]
    decide
  refine Fm.step0 (ex' := [(576, P)] ++ core m0 w) (j := 326) c.hp w316 c.he c.hS' h.fm hpc rfl
    [(0, 0, 8), (0, 520, 528)] (by decide +kernel) rfl (fun q hq ↦ List.mem_cons_of_mem _ hq) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · refine at717 c hw hT (h.leaf hw hT0 l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)) ?_ l.pc
    rw [show reg st1.data .rax = _ from l.hm.regs .rax _ rfl]
    cases hc : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .r13) (.reg .r13)) (.lit 0))).eval
        (fenv m0 [] [] st.data (Host.addrOf (k + 326)).toBitVec)
    · rw [HashSet.ite_false hc]
      exact h54
    · rw [HashSet.ite_true hc]
      show IoErrOk (reg st.data .r14)
      rw [e14]
      refine hab fun h0 ↦ of_decide_eq_false (zero8.symm.trans (of_not_t hc)) ?_
      exact (congrArg (BitVec.setWidth 8) e13).trans h0
  · refine at717 c hw hT (h.leaf hw hT0 l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)) ?_ l.pc
    rw [show reg st1.data .rax = _ from l.hm.regs .rax _ rfl]
    show IoErrOk (reg st.data .r14)
    rw [e14]
    refine hab fun h0 ↦ of_decide_eq_false (zero8.symm.trans (of_not_t l.hc.1)) ?_
    exact (congrArg (BitVec.setWidth 8) e13).trans h0
  · exact end743 c hw (h.leaf hw hT0 l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).fm l.pc
  · have ha : a.setWidth 8 = 0#8 := (congrArg (BitVec.setWidth 8) e13).symm.trans
      (of_decide_eq_true (zero8.symm.trans (of_not_f l.hc.2.1)))
    have hf0 : f = 0#64 := (e8 _).symm.trans (of_decide_eq_true (eq64.symm.trans (of_not_f l.hc.2.2.1)))
    obtain ⟨hP, hb, rfl, ln, hln, hok⟩ := go ha
    obtain ⟨cs, hcs⟩ := hf hf0
    have hne : T ≠ [] := fun h0 ↦ ne64 l.hc.1 (by
      show reg st.data .r14 = 0
      rw [e14, hb, h0]
      rfl)
    have h1 := h.leaf hw hT0 l (d := 0) (rg' := [(.rbx, BitVec.ofNat 64 (w.P + w.C.length))]) rfl rfl rfl (by simp)
    have a1 : reg st1.data .rdi = w.p := (l.hm.regs .rdi _ rfl).trans (h.load (by simp))
    have a2 : (reg st1.data .rsi).toNat = T.length :=
      (congrArg BitVec.toNat (Eq.trans (l.hm.regs .rsi _ rfl) e12)).trans (nlit (by omega))
    have hcb := h1.fm.blkCb c.he c.hS An.memP hT0
    have htx := h1.text
    have hwm : ((Kraken.label! whiteMap).toBitVec, 256) ∈ topoImageReads :=
      callee_img (l := whiteMap) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hcb htx
    refine Eventually.bind (stop_apply (c.hD.trim (M.with w.fd w.bs) σ) l.pc.1 ⟨h1.ok c.he c.hS, by
      rw [a1, a2]; exact hcb, by rw [a1, a2]; exact ⟨cs, hcs ▸ htx, by rw [← hcs]⟩,
      h1.fm.cb c.he c.hS (c.he.img_cb hwm), Nat.mod_one _⟩) fun st2 hq ↦ ?_
    rcases hq with ⟨p1, p2, ef, -, ⟨i, r1, r2⟩, r3⟩ | hq
    rotate_left
    · exact .done _ (.inr hq)
    obtain ⟨p3, h2⟩ := h1.call c.he c.hS hw hT0 l.pc.2 p1 p2 ef rfl rfl
    rw [a1] at r1 r3
    rw [a2] at r2 r3
    rw [r1] at r3
    refine at326 c hw hT r2 (trim_good h1.text hln hok hne r2 (by omega) r3) ?_ r1 (ofNat_self _).symm p3
      fun i T' hi ↦ back i T' hne ha hi
    rw [← hP]
    exact h2

/-- **From `310`**: `from_utf8`. -/
theorem at310 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap) {a b x : BitVec 64}
    (h : An M S σ0 R m0 8 σ w [] (rgU T.length a b x) 0 T st.data) (hpc : st.pc = Host.addrOf (k + 310))
    (cont : ∀ st' f, st'.pc = Host.addrOf (k + 316) →
      An M S σ0 R m0 8 σ w [(8, f), (576, reg st.data .rcx)] (rgU T.length a b x) 0 T st'.data →
      (f = 0#64 → ∃ cs : List Char, T = cs.flatMap String.utf8EncodeChar) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  refine Fm.step0 (ex' := core m0 w) (j := 316) c.hp w310 c.he c.hS' h.fm hpc rfl [(0, 0, 8), (0, 576, 584)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  exact ((h.leaf (ex' := []) hw hT0 l (d := 0) rfl rfl rfl fun _ h ↦ h).add
    (l.word 576 (.reg .rcx) (by decide) rfl rfl)).utf8 c hw hT (j := 316) l.pc
    ((l.hm.regs .rdi _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 8)) ((l.hm.regs .rsi _ rfl).trans (h.load (by simp)))
    ((l.hm.regs .rdx _ rfl).trans (h.rv (r := .r12) (by simp))) rfl rfl rfl cont

/-- **An error of the reading** ends the search. -/
theorem fail_end (c : Cx Rt M S S0 k σ0 tb e R m0) : FailTo M S k σ0 R m0 := fun st' σ' w' T' v hpc h ↦ by
  have h' : ∃ x a, a.setWidth 8 ≠ 0#8 ∧ An M S σ0 R m0 8 σ' w' [] (rgU T'.length a v x) 0 T' st'.data :=
    ⟨reg st'.data .rbx, reg st'.data .r13, h.r13, h.an.fm, h.an.rest, h.an.chunk, h.an.text, fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact h.an.rv (r := .r12) (by simp)
      · rfl
      · exact h.an.rv (r := .r14) (by simp)
      · rfl⟩
  obtain ⟨x, a, ha, h1⟩ := h'
  refine at310 c h.ok h.len h1 hpc fun st1 f p1 h2 hf ↦ ?_
  exact at316 c h.ok h.len (fun _ ↦ h.err) hf h2 p1 (fun h0 ↦ absurd h0 ha) fun _ _ _ h0 ↦ absurd h0 ha

/-- **From `310` with a line**: none at the end of the file, or the line is searched. -/
theorem line_end (c : Cx Rt M S S0 k σ0 tb e R m0) (h : Done M S σ0 R m0 σ w T st.data)
    (hpc : st.pc = Host.addrOf (k + 310))
    (back : ∀ i T', T ≠ [] → i + T'.length ≤ w.cap → BackTo M S k σ0 R m0 σ w i T') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine at310 c h.ok h.len (a := 0#64) (b := BitVec.ofNat 64 T.length)
    (x := BitVec.ofNat 64 (w.P + w.C.length)) (h.an.sub (fun _ h ↦ nomatch h) (by simp)) hpc fun st1 f p1 h1 hf ↦ ?_
  refine at316 c h.ok h.len (fun h0 ↦ absurd rfl h0) hf h1 p1 (fun _ ↦ ⟨h.rcx, rfl, rfl, ?_⟩) fun i T' h0 _ h2 ↦ back i
      T' h0 h2
  obtain ⟨l, -, h2, h3⟩ := h.line
  exact ⟨l, h2, h3⟩

end

end

end ProverAsm.Runtime.Topo.Mount
