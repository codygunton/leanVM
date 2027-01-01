module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Mount.Loop
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `find_mountpoint`: the file is opened

`at0`: the read buffer, 8 KiB. `at14`: the path and the options are written to the frame, `open_c` is called; `at86`:
its answer. `at128`: the line's buffer, 256 bytes. **`find_mount_spec`** is `FindMountSpec`.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The registers of the prologue: the path, the result's address. -/
abbrev Rg0 (m0 m : MachineData) : Prop :=
  reg m .rbx = reg m0 .rdx ∧ reg m .r12 = reg m0 .rsi ∧ reg m .r14 = reg m0 .rdi

/-- `/proc/self/mountinfo`, as the image has it. -/
def pathBytes : List UInt8 :=
  [47, 112, 114, 111, 99, 47, 115, 101, 108, 102, 47, 109, 111, 117, 110, 116, 105, 110, 102, 111]

/-- The block of an allocation, if it did not fail. -/
abbrev newBlk (p : BitVec 64) (n : Nat) : List Blk := if p = 0 then [] else [(p, n)]

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 m m1 : MachineData} {ex : List (Nat × BitVec 64)} {d : Nat}

/-- **The bytes of the frame** are none of the named ones. -/
theorem Ent.frame_named (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o n : Nat} (hn : o + n ≤ fsz + 8) :
    OffNamed tb (fb m0 + BitVec.ofNat 64 o) n := fun i hi hp ↦ by
  rw [addr_add] at hp
  exact (he.keys.named hp).2.1 (frame_scr he.stk hS (by omega))

/-- **The entry of a file function** that is called. -/
theorem Fm.ioOk (h : Fm rt S σ0 R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    IoOk rt S' σ tb [] m := by
  have h1 := h.callOk he hS (tk := []) (L' := L) (.refl _)
  refine ⟨h1, h.body.keysIo he.pre he.keys (fun p hp ↦ absurd hp not_inBlks_nil) (fun p hp ↦ ?_) h.fr.rsp0 hS h1.1.2.2,
    fun p hp ↦ absurd hp not_inBlks_nil⟩
  rcases hp with hp | hp | hp
  · exact .inl hp
  · obtain ⟨y, hy, rfl⟩ := inRange_off hp
    exact .inr (.inl (he.out.2 y hy))
  · exact .inr (.inr (.inl hp))

end

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R L : List Blk} {m0 : MachineData} {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- **From `128`**: the line's buffer is there, or the run stops. -/
theorem at128 (c : Cx Rt M S S0 k σ0 tb e R m0) {B f : BitVec 64} {fd : BitVec 32} {bs : List UInt8}
    (hf : f.toNat / 2 ^ 32 = fd.toNat) (hi : MountInfoOk bs)
    (h : Fm rt S σ0 R m0 8 σ (newBlk (reg st.data .rax) 256 ++ [(B, 8192)]) [(584, f)] st.data)
    (hr : M.Rest σ st.data.dmem fd bs) (hg : Rg0 m0 st.data) (h15 : reg st.data .r15 = B)
    (hpc : st.pc = Host.addrOf (k + 128)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine Fm.step0 (j := 757) c.hp w128 c.he c.hS' h hpc rfl [(0, 0, 8), (0, 480, 496), (0, 504, 520), (0, 528, 536),
    (0, 552, 560), (0, 592, 600)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · exact .done _ (.inr (.of_call .mountLine c.hp l.pc (one_ne (l.hm.regs .rdi _ rfl))))
  have hne : reg st.data .rax ≠ 0 := ne64 l.hc.1
  have h1 := l.fm 8 rfl rfl
  obtain ⟨p, hp⟩ : ∃ p, p = reg st.data .rax := ⟨_, rfl⟩
  rw [← hp] at hne h1
  rw [newBlk, ite_eq_right hne] at h1
  have hw : ({ p := p, cap := 256, B := B, f := f, fd := fd, bs := bs, P := 0, C := [] } : W).Ok :=
    ⟨Nat.succ_pos 255, hf, Nat.zero_le _⟩
  have h2 := ((((((((h1.perm (L' := [(B, 8192), (p, 256)]) (List.Perm.swap _ _ _)).add
    (l.word 592 (.reg .r14) (by decide) rfl hg.2.2)).add (l.word 552 (.reg .rax) (by decide) rfl hp.symm)).add
    (l.word 528 (.reg .r15) (by decide) rfl h15)).add (l.word 512 (.reg .rax) (by decide) rfl hp.symm)).add
    (l.word 504 (.lit 256) (x := BitVec.ofNat 64 256) (by decide) rfl rfl)).add
    (l.word 488 (.reg .r12) (by decide) rfl hg.2.1)).add (l.word 480 (.reg .rbx) (by decide) rfl hg.1))
  refine at139 c (w := { p := p, cap := 256, B := B, f := f, fd := fd, bs := bs, P := 0, C := [] }) (i := 0) (T := [])
    hw hi (Nat.zero_le _) ⟨h2.sub (by simp), l.rest hr, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), fun q hq ↦ ?_⟩ (l.hm.regs .rcx _ rfl) l.pc
  rw [List.mem_singleton] at hq
  subst hq
  exact l.hm.regs .rbx _ rfl

end

end

@[expose] public section

/-- **What `open_c` answers**: an error, or the descriptor `fd` in the word at `436`. -/
def Opened {rt : Runtime} (M : MountInfo rt) (σ : RtState) (m0 : MachineData) (d : DataMem) : Prop :=
  (WordAt d (fb m0 + BitVec.ofNat 64 432) 4 1 ∧ ∃ v, IoErrOk v ∧ WordAt d (fb m0 + BitVec.ofNat 64 440) 8 v.toNat) ∨
    (WordAt d (fb m0 + BitVec.ofNat 64 432) 4 0 ∧ ∃ (fd : BitVec 32) (bs : List UInt8),
      WordAt d (fb m0 + BitVec.ofNat 64 436) 4 fd.toNat ∧ MountInfoOk bs ∧ M.Rest σ d fd bs)

end

public section

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R L : List Blk} {m0 : MachineData} {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- **From `86`**: the file is open, or the read buffer is freed and the result is none. -/
theorem at86 (c : Cx Rt M S S0 k σ0 tb e R m0) {B : BitVec 64} (h : Fm rt S σ0 R m0 8 σ [(B, 8192)] [] st.data)
    (ho : Opened M σ m0 st.data.dmem) (hg : Rg0 m0 st.data) (h15 : reg st.data .r15 = B)
    (hpc : st.pc = Host.addrOf (k + 86)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine Fm.step0 (j := 0) c.hp w86 c.he c.hS' h hpc rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩ <;> have h1 := l.fm 8 rfl rfl <;>
    have hz : ∀ o, o + 8 ≤ fsz + 8 → ∀ y < 8, st1.data.dmem.get? (fb m0 + BitVec.ofNat 64 (o + y)) =
      st.data.dmem.get? (fb m0 + BitVec.ofNat 64 (o + y)) := (fun _ _ _ _ ↦ l.same [] rfl _ fun ⟨_, h, _⟩ ↦ nomatch h)
          <;>
    have hg1 : Rg0 m0 st1.data := ⟨(l.hm.regs .rbx _ rfl).trans hg.1, (l.hm.regs .r12 _ rfl).trans hg.2.1,
      (l.hm.regs .r14 _ rfl).trans hg.2.2⟩ <;>
    have h151 := (l.hm.regs .r15 _ rfl).trans h15
  · -- The file is open.
    rcases ho with ⟨t1, -⟩ | ⟨-, fd, bs, t1, hi, hr⟩
    · refine absurd l.hc.1 ?_
      show (!(CmpOp.apply .eq .W32 ((Sym.load 0 432 4).eval _) (BitVec.ofNat 64 1))) ≠ true
      rw [show (Sym.load 0 432 4).eval _ = BitVec.ofNat 64 1 from
        load_word (a := fb m0 + BitVec.ofNat 64 432) rfl t1]
      decide
    have t2 : WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 436) 4 fd.toNat := t1.of_agree fun y hy ↦ by
      rw [addr_add]
      exact hz 436 (by decide) y (by omega)
    refine Fm.stepS (j := 128) c.hp w117 c.he c.hS' h1 (h1.rt_slot c.he (by simp [runtimeSyms])) l.pc rfl [(0, 0, 8),
      (0, 432, 480), (0, 588, 592)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st2 l2 ↦ ?_, trivial⟩
    have ev : ∀ Rs ret, (Sym.load 0 436 4).eval (fenv m0 [] Rs st1.data ret) = BitVec.ofNat 64 fd.toNat := fun _ _ ↦
      load_word (a := fb m0 + BitVec.ofNat 64 436) rfl t2
    have hfd := fd.isLt
    have t3 := word_written l2.hm (r := 0) (o := 588) (n := 4) (b := fb m0) (sz := fsz + 8) rfl (by decide)
      (v := .load 0 436 4) (by decide +kernel) (by rw [ev, nlit (by omega)]; omega)
    rw [ev, nlit (by omega)] at t3
    have h2 := l2.fm 0 rfl rfl
    obtain ⟨f, f1⟩ := h2.anyWord c.he c.hS' (o := 584) (by decide)
    have hf : f.toNat / 2 ^ 32 = fd.toNat := by
      have h3 := word_high f1 (BitVec.isLt _)
      rw [addr_add] at h3
      exact h3.2.symm.trans t3.2
    have hr2 : M.Rest σ st2.data.dmem fd bs := l2.rest (l.rest hr)
    have hok := with_ok (h2.callOk c.he c.hS (tk := []) (L' := [(B, 8192)]) (.refl _)) hr2
    have a1 : (reg st2.data .rdi).toNat = 256 := congrArg BitVec.toNat (l2.hm.regs .rdi _ rfl)
    refine Eventually.bind (Spec.apply (malloc_with c.hD.file.malloc fd bs σ) l2.pc.1
      ⟨hok.1.1, by rw [a1]; decide, (by call_rule h2.fr.df)⟩) fun st3 ⟨p1, p2, ⟨σ', ha⟩, p3⟩ ↦ ?_
    rw [a1] at ha
    obtain ⟨ef, hr3⟩ := with_eff (Eff.of_allocated ha p3)
    have b := (h2.add f1).ret0 c.he c.hS l2.pc.2 p1 p2 ef (List.Perm.refl _) rfl
    exact at128 c hf hi b.fm hr3 ⟨(b.sv .rbx rfl).trans ((l2.hm.regs .rbx _ rfl).trans hg1.1),
      (b.sv .r12 rfl).trans ((l2.hm.regs .r12 _ rfl).trans hg1.2.1),
      (b.sv .r14 rfl).trans ((l2.hm.regs .r14 _ rfl).trans hg1.2.2)⟩
      ((b.sv .r15 rfl).trans ((l2.hm.regs .r15 _ rfl).trans h151)) b.pc
  · -- An error.
    rcases ho with ⟨-, v, hv, t1⟩ | ⟨t1, -⟩
    rotate_left
    · refine absurd l.hc.1 ?_
      show (!(CmpOp.apply .eq .W32 ((Sym.load 0 432 4).eval _) (BitVec.ofNat 64 1))) ≠ false
      rw [show (Sym.load 0 432 4).eval _ = BitVec.ofNat 64 0 from
        load_word (a := fb m0 + BitVec.ofNat 64 432) rfl t1]
      decide
    have h1' := h1.add (o := 440) (x := v) (t1.of_agree fun y hy ↦ by
      rw [addr_add]
      exact hz 440 (by decide) y hy)
    refine Fm.stepS (ex' := []) (j := 95) c.hp w88 c.he c.hS' h1' (h1.rt_slot c.he (by simp [runtimeSyms])) l.pc rfl
      [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) rfl ⟨fun st2 l2 ↦ ?_, trivial⟩
    refine Eventually.bind ((l2.fm 0 rfl rfl).free c l2.pc ((l2.hm.regs .rdi _ rfl).trans h151) (L' := [])
      (List.Perm.refl _) rfl) fun st3 ⟨σ', b, _⟩ ↦ ?_
    refine end95 c b.fm ((b.sv .r14 rfl).trans ((l2.hm.regs .r14 _ rfl).trans hg1.2.2)) ?_ b.pc
    have e1 : reg st3.data .rbx = v :=
      (b.sv .rbx rfl).trans ((l2.hm.regs .rbx _ rfl).trans (h1'.fr.load (x := v) (by simp)))
    rw [e1]
    exact hv

omit [Host] in
/-- The path's first 16 bytes, as the image has them. -/
theorem path_words : (∀ i < 8, some (byteOf (BitVec.ofNat 64 7310238724270485551) i) = mountInfoPath[i]?) ∧
    ∀ i < 8, some (byteOf (BitVec.ofNat 64 8389772277271455340) i) = mountInfoPath[8 + i]? := by decide +kernel

omit [Host] in
theorem path_vals : (∀ i < 8, some (UInt8.ofNat ((BitVec.ofNat 64 7310238724270485551).toNat / 256 ^ i)) =
      mountInfoPath[i]?) ∧
    ∀ i < 8, some (UInt8.ofNat ((BitVec.ofNat 64 8389772277271455340).toNat / 256 ^ i)) = mountInfoPath[8 + i]? := by
  decide +kernel

omit [Host] in
theorem path_str : mountInfoPath.take 20 = pathBytes ∧ mountInfoPath.length = 21 := by decide +kernel

/-- **From `14`**: the path and the options are written, and the file is opened. -/
theorem at14 (c : Cx Rt M S S0 k σ0 tb e R m0)
    (h : Fm rt S σ0 R m0 8 σ (newBlk (reg st.data .rax) 8192) [] st.data) (hg : Rg0 m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 14)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hfz : fsz = 656 := rfl
  have hSf := c.hS'
  have hr1 := c.he.stk.1
  have hr2 := c.he.stk.2.1
  have hir : ((Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.476").toBitVec, 20) ∈ topoImageReads :=
    callee_img (by decide +kernel)
  have hiw := c.he.img_win h.body.kept hir (Nat.succ_pos 19)
  have hib : BytesAt st.data.dmem (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.476").toBitVec
      (mountInfoPath.take 20) := by
    have hs : BytesAt m0.dmem (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.476").toBitVec pathBytes :=
      c.he.img.2.2.2.2.2.2.2.2.2.2.2.2.1 (".Lanon.d74135bdccc798679365a46b1d65ca28.476", pathBytes) (by decide +kernel)
    rw [path_str.1]
    exact c.he.img_bytes h.body hir (Nat.le_refl 20) hs
  have hpl := path_str.2
  have hb : ∀ i < 16, st.data.dmem.get? ((Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.476").toBitVec +
      BitVec.ofNat 64 i) = mountInfoPath[i]? := fun i hi ↦ by
    rw [hib i (by rw [List.length_take]; omega), List.getElem_take, List.getElem?_eq_getElem]
  have hal : ((Sym.bin .and .W64 (.ptr 0 8) (.lit 15)).eval (fenv m0 [] [((Kraken.label!
      ".Lanon.d74135bdccc798679365a46b1d65ca28.476").toBitVec, 16)] st.data (Host.addrOf (k + 86)).toBitVec)).toNat <
      1 := by
    refine (congrArg BitVec.toNat (ev_and.trans (congrArg₂ (· &&& ·) (eval_ptr (sz := fsz + 8) rfl 8)
      (show _ = BitVec.ofNat 64 15 from rfl)))).trans_lt ?_
    rw [BitVec.toNat_and, fr_off c.he.stk hSf (o := 8) (by decide), nlit (n := 15) (by decide),
      show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := c.he.io.1.1.2.2
    omega
  refine Fm.stepB (j := 86) c.hp w14 c.he c.hS' h [] [((Kraken.label!
      ".Lanon.d74135bdccc798679365a46b1d65ca28.476").toBitVec, 16)] hpc rfl rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr
      subst hr
      exact ⟨Nat.succ_pos 15, fun i hi ↦ hiw.2.1 i (Nat.lt_of_lt_of_le hi (show 16 ≤ 20 by decide)), by
        have := hiw.2.2.1
        unfold NoWrap at this ⊢
        simp only at this ⊢
        omega, fun i hi ↦ hiw.2.2.2 i (Nat.lt_of_lt_of_le hi (show 16 ≤ 20 by decide))⟩) .nil
    (fun _ h ↦ nomatch h) trivial ⟨rfl, trivial⟩ (fun x hx i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine (hb (0 + i) (by simp only at hi; omega)).trans ?_
        rw [Nat.zero_add]
        exact (path_words.1 i hi).symm
      · exact (hb (8 + i) (by simp only at hi; omega)).trans (path_words.2 i hi).symm) trivial ⟨hal, trivial⟩
    [(0, 0, 29), (0, 408, 424)] (by decide +kernel) rfl (fun _ h ↦ h) rfl (fun _ h ↦ nomatch h)
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · -- No memory.
    have h0 : reg st.data .rax = 0 := by
      have h1 := of_decide_eq_true (eq64.symm.trans l.hc.1)
      rw [and64] at h1
      exact h1
    have h1 := l.fm 8 rfl rfl
    rw [newBlk, ite_eq_left h0] at h1
    refine end95 c h1 ((l.hm.regs .r14 _ rfl).trans hg.2.2) ?_ l.pc
    unfold IoErrOk
    rw [show reg st1.data .rbx = (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.4").toBitVec from
      l.hm.regs .rbx _ rfl, c.he.img.2.2.2.2.2.2.1 _ (by simp [topoMessages])]
    decide
  have hne : reg st.data .rax ≠ 0 := ne64 l.hc.1
  have h1 := l.fm 0 rfl rfl
  obtain ⟨B, hB⟩ : ∃ B, B = reg st.data .rax := ⟨_, rfl⟩
  rw [← hB] at hne h1
  rw [newBlk, ite_eq_right hne] at h1
  have wr : ∀ (o n : Nat) (v : BitVec 64), o + n ≤ fsz + 8 → ((List.range n).all fun i ↦
      decide (findWrite 0 (o + i) w14.S1.mem = some (.lit v.toNat, i))) = true → v.toNat < 256 ^ n →
      ∀ i < n, st1.data.dmem.get? (fb m0 + BitVec.ofNat 64 (o + i)) = some (UInt8.ofNat (v.toNat / 256 ^ i)) :=
    fun o n v ho hw hv i hi ↦ by
      have ev : (Sym.lit v.toNat).eval (fenv m0 [] [((Kraken.label!
          ".Lanon.d74135bdccc798679365a46b1d65ca28.476").toBitVec, 16)] st.data (Host.addrOf (k + 86)).toBitVec) = v :=
        ofNat_self v
      have h2 := word_written l.hm (r := 0) (o := o) (n := n) (b := fb m0) (sz := fsz + 8) rfl ho (v := .lit v.toNat)
        (fun i hi ↦ of_decide_eq_true (List.all_eq_true.mp hw i (List.mem_range.mpr hi))) (by rw [ev]; exact hv)
      rw [ev] at h2
      rw [← addr_add]
      exact h2.byte hi
  have b0 := wr 8 8 (BitVec.ofNat 64 7310238724270485551) (by decide) (by decide +kernel) (by decide)
  have b1 := wr 16 8 (BitVec.ofNat 64 8389772277271455340) (by decide) (by decide +kernel) (by decide)
  have b2 := wr 24 4 (BitVec.ofNat 64 1868983913) (by decide) (by decide +kernel) (by decide)
  have b3 := wr 28 1 (BitVec.ofNat 64 0) (by decide) (by decide +kernel) (by decide)
  have b4 := wr 408 8 (BitVec.ofNat 64 1881195675648) (by decide) (by decide +kernel) (by decide)
  have b5 := wr 416 8 (BitVec.ofNat 64 1) (by decide) (by decide +kernel) (by decide)
  have hpath : BytesAt st1.data.dmem (fb m0 + BitVec.ofNat 64 8) mountInfoPath := fun i hi ↦ by
    rw [addr_add, ← List.getElem?_eq_getElem hi]
    rw [hpl] at hi
    by_cases h8 : i < 8
    · exact (b0 i h8).trans (path_vals.1 i h8)
    by_cases h16 : i < 16
    · have h2 := (b1 (i - 8) (by omega)).trans (path_vals.2 (i - 8) (by omega))
      rwa [show 16 + (i - 8) = 8 + i by omega, show 8 + (i - 8) = i by omega] at h2
    by_cases h20 : i < 20
    · have h2 := (b2 (i - 16) (by omega)).trans ((show ∀ j < 4, some (UInt8.ofNat ((BitVec.ofNat 64 1868983913).toNat /
        256 ^ j)) = mountInfoPath[16 + j]? by decide +kernel) (i - 16) (by omega))
      rwa [show 24 + (i - 16) = 8 + i by omega, show 16 + (i - 16) = i by omega] at h2
    · obtain rfl : i = 20 := by omega
      exact (b3 0 (by decide)).trans (show some (UInt8.ofNat ((BitVec.ofNat 64 0).toNat / 256 ^ 0)) =
          mountInfoPath[20]? by
        decide +kernel)
  have a1 : reg st1.data .rdi = fb m0 + BitVec.ofNat 64 432 := (l.hm.regs .rdi _ rfl).trans
    (eval_ptr (sz := fsz + 8) rfl 432)
  have a2 : reg st1.data .rsi = fb m0 + BitVec.ofNat 64 8 := (l.hm.regs .rsi _ rfl).trans
    (eval_ptr (sz := fsz + 8) rfl 8)
  have a3 : reg st1.data .rdx = fb m0 + BitVec.ofNat 64 408 := (l.hm.regs .rdx _ rfl).trans
    (eval_ptr (sz := fsz + 8) rfl 408)
  have out : ∀ (o n : Nat), 8 ≤ o → 0 < n → o + n ≤ fsz + 8 → OutOk σ S0 st1.data (fb m0 + BitVec.ofNat 64 o) n :=
    fun o n h8 hn ho ↦ (h1.outOk c.he c.hS h8 ho hn).1
  have hopt : ReadOpts st1.data.dmem (fb m0 + BitVec.ofNat 64 408) := by
    refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, wordAt_of_digits (by decide) fun i hi ↦ ?_, fun i h1 h2 ↦ ?_⟩
    · rw [addr_add]
      exact b4 i hi
    · obtain rfl : i = 0 := by omega
      rw [addr_add, addr_add]
      exact b5 0 (by decide)
    · have h3 := b5 (i - 8) (by omega)
      rw [show 416 + (i - 8) = 408 + i by omega] at h3
      rw [addr_add, h3]
      exact (show ∀ j < 6, 1 ≤ j → some (UInt8.ofNat ((BitVec.ofNat 64 1).toNat / 256 ^ j)) = some 0 by
        decide +kernel) (i - 8) (by omega) (by omega)
  refine Eventually.bind (stop_apply (c.hD.opens σ) l.pc.1 ⟨h1.ioOk c.he c.hS, by
    rw [a1]; exact ⟨out 432 16 (by decide) (by decide) (by decide), c.he.frame_named hSf (by decide)⟩, by
    rw [a1, a3]
    refine ⟨(out 408 16 (by decide) (by decide) (by decide)).1, c.he.frame_named hSf (by decide), .inr ?_, hopt⟩
    rw [fr_off c.he.stk hSf (by decide), fr_off c.he.stk hSf (by decide)]
    omega, by
    rw [a2, hpl]; exact (out 8 21 (by decide) (by decide) (by decide)).1, by
    rw [a2, hpl]; exact c.he.frame_named hSf (by decide), by rw [a2]; exact hpath⟩) fun st2 hq ↦ ?_
  rcases hq with ⟨p1, p2, σ', ef, hres⟩ | hq
  rotate_left
  · exact .done _ (.inr hq)
  rw [a1] at ef hres
  have b := h1.ret c.he c.hS l.pc.2 p1 p2 ef (List.Perm.refl _) (ex' := []) (fun p hp ↦ .inl ?_) (fun _ h ↦ nomatch h)
      rfl
    fun o ho i hi hp ↦ ?_
  · refine at86 c (B := B) b.fm ?_ ⟨(b.sv .rbx rfl).trans ((l.hm.regs .rbx _ rfl).trans hg.1),
      (b.sv .r12 rfl).trans ((l.hm.regs .r12 _ rfl).trans hg.2.1),
      (b.sv .r14 rfl).trans ((l.hm.regs .r14 _ rfl).trans hg.2.2)⟩
      ((b.sv .r15 rfl).trans ((l.hm.regs .r15 _ rfl).trans hB.symm)) b.pc
    simp only [addr_add] at hres
    exact hres
  · rcases hp with hp | hp
    · obtain ⟨y, hy, rfl⟩ := inRange_off hp
      refine .inl ?_
      rw [addr_add, scratch_iff hr1, fr_off c.he.stk hSf (by omega)]
      omega
    · exact .inr (.inr hp)
  · have ho' : 608 ≤ o ∧ o ≤ 656 := by
      simp only [kept, pu, List.map_nil, List.map_cons, List.nil_append, List.cons_append, List.mem_cons,
        List.not_mem_nil, or_false] at ho
      omega
    rcases hp with hp | hp
    · exact frame_miss c.he.stk hSf (a := 432) (n := 16) (by decide) (by decide) (by omega) (by omega) hp
    · obtain ⟨y, hy, hq⟩ := inRange_off hp
      exact (c.he.osf.2.2 y hy).2 (hq ▸ frame_scr c.he.stk hSf (by omega))

/-- **The entry**: the read buffer. -/
theorem at0 (c : Cx Rt M S S0 k σ0 tb e R m0) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hk0 : KeptOff (Zone σ0 [] m0) m0.dmem m0.dmem := kept_start
  have hB0 : Body rt σ0 [] (WrF S m0) R m0 σ0 [] m0 := Body.start c.he.pre c.hR
  have hl : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hsw : Win S m0 m0 (gotAddr "malloc", 8) := slot_win c.he.pre hB0.at_ hl
  refine wstep (F := fsz) (m0 := m0) (Ws := []) (Rs := [(gotAddr "malloc", 8)]) (j := 14) c.hp w0
    (st := ⟨m0, Host.addrOf (k + 0)⟩) (wenv_wf c.he.stk c.hS' (stack_kept hk0 c.he.pre no_blk) (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr
      subst hr
      exact hsw) .nil fun _ h ↦ nomatch h) rfl rfl rfl ⟨rfl, rfl, trivial⟩ ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩
    ⟨rfl, trivial⟩ (fun x hx ↦ by
      rw [List.mem_singleton] at hx
      subst hx
      exact slot_kn (hB0.at_.2.2.1 _ hl).1) trivial trivial [(0, 0, 8), (0, 608, 656)] (by decide +kernel)
    fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := h
  have hB1 : Body rt σ0 [] (WrF S m0) R m0 σ0 [] st1.data := hB0.leaf (Ws := []) c.he.wr c.he.stk c.hS' (fun _
      h ↦ nomatch h) hk hs
    rfl (Nat.le_refl _) (fun _ h ↦ .inl h) fun _ h ↦ nomatch h
  have hf1 : Fr fsz 0 [] pu [] m0 st1.data := Fr.start (Ws := []) c.he.stk c.hS' (fun _ h ↦ nomatch h) c.he.io.1.1.2.1
      hm hs rfl rfl
    (by decide +kernel) rfl
  have h1 : Fm rt S σ0 R m0 0 σ0 [] [] st1.data :=
    ⟨hB1, hf1, (hm.regs .rbp _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 648)⟩
  have a1 : (reg st1.data .rdi).toNat = 8192 := congrArg BitVec.toNat (hm.regs .rdi _ rfl)
  have hcp := h1.callPre c.he c.hS
  refine Eventually.bind (Spec.apply (c.hD.malloc σ0) hpc1.1 ⟨hcp.1, by rw [a1]; decide, (by call_rule h1.fr.df)⟩)
    fun st2 ⟨p1, p2, ⟨σ', ha⟩, p3⟩ ↦ ?_
  rw [a1] at ha
  have b := h1.ret0 c.he c.hS hpc1.2 p1 p2 (Eff.of_allocated ha p3) (L' := []) (List.Perm.refl _) rfl
  have hL := b.fm
  rw [List.append_nil] at hL
  exact at14 c hL ⟨(b.sv .rbx rfl).trans (hm.regs .rbx _ rfl), (b.sv .r12 rfl).trans (hm.regs .r12 _ rfl),
    (b.sv .r14 rfl).trans (hm.regs .r14 _ rfl)⟩ b.pc

/-- **`find_mountpoint`** meets its contract. `S0` is the stack of each callee. -/
theorem find_mount_spec (hp : NativeRustcX64.Placed code k) (hD : MountDeps Rt M S0 tb e) (h24 : 24 ≤ S0) (hS : 656 + S0 ≤ S) :
    FindMountSpec rt S tb := by
  rintro σ0 m0 ⟨h1, h2, h3⟩
  rw [show Kraken.label! findMountLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact at0 (R := σ0.live) (tb := tb) (e := e) ⟨⟨h1, h2, h3⟩, List.Perm.refl _, hS, h24, hp, hD⟩

#guard_axioms find_mount_spec

end

end

end ProverAsm.Runtime.Topo.Mount
