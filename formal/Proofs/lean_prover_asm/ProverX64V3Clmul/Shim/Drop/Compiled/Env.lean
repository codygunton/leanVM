module

public import ProverX64V3Clmul.Shim.Drop.Compiled.Layout

/-!
# The `CompiledProgram` drop: the environments its blocks run in

Each block of `drop_glue::<CompiledProgram>` runs from one of the start states of `Compiled.Exec` or
`Hints.Exec` in an environment `Hints.E` whose region 0 is the frame. This module gives, at a state of
the run (`Tail`), the areas those regions are (the program, the jump table, `free`'s GOT slot, a
group's control bytes, a bucket, an `RHint`), the start states' matches, and the words a block reads:
the program's and the hint map's fields, the buckets' and the `RHint`s' words, which keep their entry
values until the drop frees their block. `C0.run` runs a block that is not a call.
-/

namespace ProverX64V3Clmul.Shim.Drop.Compiled

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram
open ProverX64V3Clmul.Shim.Drop.Hints (hF E LW got fb table ups wordOf_lt get?_of_wordOf)


public section


variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

section
variable (C : C0 k rt S Sf σ a m0 mp)
include C

section
variable (B : Tail hF rt S σ (cb m0 a) m0 mp d st)
include B

/-! ## Areas -/

theorem C0.frmOk : Mapped st.data.dmem (frm hF m0).1 (frm hF m0).2 ∧ NoWrap (frm hF m0).1 (frm hF m0).2 :=
  ⟨C.V.frm_mapped (B.kept C.P), C.V.frm_noWrap⟩

/-- The program's area, the frame apart. -/
theorem C0.pArea : (Mapped st.data.dmem a 128 ∧ NoWrap a 128) ∧ Apart (frm hF m0).1 (frm hF m0).2 a 128 :=
  C.V.area_obj (B.kept C.P) (o := (a, 128)) (by simp [objs]) within_self (by decide)

theorem C0.jtArea : (Mapped st.data.dmem jtA 64 ∧ NoWrap jtA 64) ∧ Apart (frm hF m0).1 (frm hF m0).2 jtA 64 :=
  C.V.area_obj (B.kept C.P) (o := (jtA, 64)) (by simp [objs]) within_self (by decide)

theorem C0.gotArea : (Mapped st.data.dmem got.1 got.2 ∧ NoWrap got.1 got.2) ∧
    Apart (frm hF m0).1 (frm hF m0).2 got.1 got.2 :=
  C.V.area_got (B.kept C.P)

/-! ## The program's words -/

/-- The program's word `j`, at any state of the run. -/
theorem C0.pword {o j : Nat} (ho : o = 8 * j) (hj : j < 16) :
    wordOf st.data.dmem (a + BitVec.ofNat 64 o) 8 = fieldOf m0.dmem a j := by
  subst ho
  exact B.wordOf_obj C.V C.P (o := (a, 128)) (by simp [objs])
    (within_add (C.V.obj (a, 128) (by simp [objs])).2.1 (by omega) (by decide))

/-- The hint map's word `j`, at any state of the run. -/
theorem C0.hword {o j : Nat} (ho : o = 72 + 8 * j) (hj : j < 4) :
    wordOf st.data.dmem (a + BitVec.ofNat 64 o) 8 = fieldOf m0.dmem (hA a) j := by
  subst ho
  unfold fieldOf hA
  rw [add_add_ofNat]
  exact B.wordOf_obj C.V C.P (o := (a, 128)) (by simp [objs])
    (within_add (C.V.obj (a, 128) (by simp [objs])).2.1 (by omega) (by decide))

end

theorem C0.p_got : Apart a 128 got.1 got.2 :=
  C.V.apart_og (o := (a, 128)) (by simp [objs]) within_self (by decide)

theorem C0.jt_got : Apart jtA 64 got.1 got.2 :=
  C.V.apart_og (o := (jtA, 64)) (by simp [objs]) within_self (by decide)

/-- A frame word in the locals, the same in two memories that agree on the locals. -/
theorem C0.loc_word {d d' : DataMem} (hl : ∀ x, Loc hF m0 x → d'.get? x = d.get? x) {off : Nat}
    (h8 : 8 ≤ off) (h48 : off + 8 ≤ 48) :
    wordOf d' (fb m0 + BitVec.ofNat 64 off) 8 = wordOf d (fb m0 + BitVec.ofNat 64 off) 8 :=
  C.V.loc_word hl h8 h48

/-- `free`'s GOT slot holds `free`'s address, at any state of the run. -/
theorem C0.got_byte {d : List Blk} (T : Tail hF rt S σ (cb m0 a) m0 mp d st) {j : Nat}
    (hj : j < 8) : st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j) := by
  rw [T.get_got C.V C.P hj]
  obtain ⟨hm, hw⟩ := (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1
  rw [get?_of_wordOf hm hj, hw, LibcWitness.byteOf_eq]

/-! ## A block that is not a call -/

/-- **A block that is not a call**, from `S0` in the environment `E` of `rest`, its writes in the
locals: `Tail` after it, and the frame's words it does not write as before. -/
theorem C0.run (T : Tail hF rt S σ (cb m0 a) m0 mp d st) {rest : List Blk} {ret : BitVec 64}
    {S0 S' : SState} {bt : List Directive} {j : Nat} {x : Exit} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Isa.IsaCompiledProgramCompiledProgram.code j) (hne : bt ≠ []) (hx : exec bt S0 = some (S', x))
    (hnc : ∀ l, x ≠ .call l) (hwf : (E m0 st.data rest ret).WF) (hm : Match (E m0 st.data rest ret) S0 st.data)
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 8 + hF.L)
    (hrsp : S'.reg .rsp = S0.reg .rsp ∧ (S0.reg .rsp).isSome = true) (hpc : st.pc = Host.addrOf (k + j))
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp d st' →
      Match (E m0 st.data rest ret) S' st'.data →
      (∀ off, off + 8 ≤ hF.P + 16 → (∀ w ∈ S'.mem, w.r = 0 ∧ (w.off + w.n ≤ off ∨ off + 8 ≤ w.off)) →
        wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
          wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8) →
      PcOk (E m0 st.data rest ret) x (Host.addrOf (k + j + bt.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  T.write C.V C.P C.hdk (hk.trans C.hp.1 hne) hx hnc hwf hm rfl rfl hw hrsp hpc
    fun st' B' hm' _ hpc' ↦ cont st' B' hm'
      (fun _ hle hw' ↦ loc_kept hwf hm' rfl C.V.frm_noWrap hle hw') hpc'

/-- The label of a block of the drop: its address. -/
theorem C0.lbl {l : Label} {j : Nat} (hl : Isa.IsaCompiledProgramCompiledProgram.code[j]? = some (.label l)) :
    Kraken.label! l = Host.addrOf (k + j) :=
  C.hp.label hl

end

section
variable (C : Cx k rt S Sf σ a m0 mp)
  (B : Tail hF rt S σ (cb m0 a) m0 mp d st)
include C B

/-! ## Areas -/

theorem Cx.grpArea (hd : d <+: pre m0 a (itm m0 a)) {g : Nat} (hg : 16 * g ≤ msk m0 a) :
    (Mapped st.data.dmem (ctl m0 a + BitVec.ofNat 64 (16 * g)) 16 ∧
      NoWrap (ctl m0 a + BitVec.ofNat 64 (16 * g)) 16) ∧
    Apart (frm hF m0).1 (frm hF m0).2 (ctl m0 a + BitVec.ofNat 64 (16 * g)) 16 :=
  C.V.area_blk (B.kept C.P) C.table_mem (C.table_not hd) (C.group_in hg) (by decide)

theorem Cx.bkArea (hd : d <+: pre m0 a (itm m0 a)) {t : Nat} (ht : t < itm m0 a) :
    (Mapped st.data.dmem (bk m0 a t) 32 ∧ NoWrap (bk m0 a t) 32) ∧
      Apart (frm hF m0).1 (frm hF m0).2 (bk m0 a t) 32 :=
  C.V.area_blk (B.kept C.P) C.table_mem (C.table_not hd) (C.bucket_in (C.fiAt_le ht).1).1 (by decide)

theorem Cx.elArea {t j : Nat} (ht : t < itm m0 a) (hj : j < vlen m0 a t)
    (hn : (BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t) ∉ d) :
    (Mapped st.data.dmem (elem m0 a t j) 40 ∧ NoWrap (elem m0 a t j) 40) ∧
      Apart (frm hF m0).1 (frm hF m0).2 (elem m0 a t j) 40 :=
  C.V.area_blk (B.kept C.P) (C.vec_blk ht (by omega)).2.1 hn (C.elem_in ht hj) (by decide)

end

/-! ## Areas apart -/

section
variable (C : Cx k rt S Sf σ a m0 mp)
include C

theorem Cx.p_grp {g : Nat} (hg : 16 * g ≤ msk m0 a) :
    Apart a 128 (ctl m0 a + BitVec.ofNat 64 (16 * g)) 16 :=
  C.V.apart_ob (o := (a, 128)) (by simp [objs]) C.table_mem within_self (C.group_in hg) (by decide) (by decide)

theorem Cx.jt_el {t j : Nat} (ht : t < itm m0 a) (hj : j < vlen m0 a t) :
    Apart jtA 64 (elem m0 a t j) 40 :=
  C.V.apart_ob (o := (jtA, 64)) (by simp [objs]) (C.vec_blk ht (by omega)).2.1 within_self
    (C.elem_in ht hj) (by decide) (by decide)

theorem Cx.el_got {t j : Nat} (ht : t < itm m0 a) (hj : j < vlen m0 a t) :
    Apart (elem m0 a t j) 40 got.1 got.2 :=
  C.V.apart_bg (C.vec_blk ht (by omega)).2.1 (C.elem_in ht hj) (by decide)

end

/-! ## The table's words -/

section
variable (C : Cx k rt S Sf σ a m0 mp)
  (B : Tail hF rt S σ (cb m0 a) m0 mp d st)
include C B

/-- A byte of the table, before the drop frees it. -/
theorem Cx.tbl_get (hd : d <+: pre m0 a (itm m0 a)) {x : BitVec 64}
    (hx : InRange (table (ctl m0 a) (msk m0 a)).1 (table (ctl m0 a) (msk m0 a)).2 x) :
    st.data.dmem.get? x = m0.dmem.get? x :=
  B.get_blk C.V C.P C.table_mem (C.table_not hd) hx

/-- A word of a bucket, before the drop frees the table. -/
theorem Cx.bk_word (hd : d <+: pre m0 a (itm m0 a)) {t : Nat} (ht : t < itm m0 a) {off n : Nat}
    (ho : off + n ≤ 32) (hn : 0 < n) :
    wordOf st.data.dmem (bk m0 a t + BitVec.ofNat 64 off) n = wordOf m0.dmem (bk m0 a t + BitVec.ofNat 64 off) n :=
  B.wordOf_blk C.V C.P C.table_mem (C.table_not hd)
    (Within.trans (within_add (C.bkArea B hd ht).1.2 ho hn) (C.bucket_in (C.fiAt_le ht).1).1)

end

/-! ## Memory a run keeps -/

section
variable (C : Cx k rt S Sf σ a m0 mp)
include C

/-- A word of the `j`th `RHint` of the `t`th full bucket, before the drop frees its bucket's buffer. -/
theorem Cx.el_word {t j j' : Nat} (T : Tail hF rt S σ (cb m0 a) m0 mp
      (pre m0 a t ++ ups (rbk m0 a t) j') st) (ht : t < itm m0 a) (hj : j < vlen m0 a t)
    (hj' : j' ≤ vlen m0 a t) {off n : Nat} (ho : off + n ≤ 40) (hn : 0 < n) :
    wordOf st.data.dmem (elem m0 a t j + BitVec.ofNat 64 off) n =
      wordOf m0.dmem (elem m0 a t j + BitVec.ofNat 64 off) n := by
  obtain ⟨-, hm, hnot⟩ := C.vec_blk ht (by omega)
  exact T.wordOf_blk C.V C.P hm (hnot j' hj')
    ((within_add (C.elArea T ht hj (hnot j' hj')).1.2 ho hn).trans (C.elem_in ht hj))

end

/-! ## The start states' matches -/

section
variable [Kraken.Labels] {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 hF.P) (ret : BitVec 64)
include hr

omit [Host] in
theorem m_p (h13 : m.regs.get64 .r13 = a) : Match (E m0 m [(a, 128)] ret) pS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, h13.trans (BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial

omit [Host] in
theorem m_pg (h13 : m.regs.get64 .r13 = a)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(a, 128), got] ret) pgS m :=
  m_got ret (r := 1) (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, h13.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
theorem m_g0 {c : BitVec 64} (h8 : LW m0 m.dmem 8 a.toNat)
    (hc : wordOf m.dmem (a + BitVec.ofNat 64 72) 8 = c.toNat) (hal : c.toNat % 16 = 0) :
    Match (E m0 m [(a, 128), (c, 16)] ret) gS0 m :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial ⟨align16 hal, trivial⟩
    ⟨(load_frame h8).trans (BitVec.add_zero _).symm,
      (by
        show (E m0 m _ ret).load 1 72 8 = c + BitVec.ofInt 64 0
        rw [load_rest (r := 0) rfl, hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact (BitVec.add_zero _).symm),
      trivial⟩

omit [Host] in
theorem m_t (h8 : LW m0 m.dmem 8 a.toNat)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(a, 128), got] ret) tS m :=
  m_got ret (r := 1) (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial
    trivial ⟨(load_frame h8).trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
theorem m_rh {e : BitVec 64} (h14 : m.regs.get64 .r14 = e + BitVec.ofNat 64 16)
    (hbx : m.regs.get64 .rbx = jtA) (htag : wordOf m.dmem e 4 < 16)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(e, 40), (jtA, 64), got] ret) rhS m :=
  m_got ret (r := 2) (match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, h14, hbx.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, trivial⟩
    ⟨by
      show ((E m0 m _ ret).load 1 0 4).toNat < 16
      rw [load_rest (r := 0) rfl, BitVec.toNat_ofNat]
      simp only [BitVec.add_zero]
      have := wordOf_lt m.dmem e 4
      rw [Nat.mod_eq_of_lt (by omega)]
      exact htag, trivial⟩
    ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

end

omit [Host] in
theorem m_e [Kraken.Labels] (hh : reg m0 .rdi = a) :
    Match (E m0 m0 [(a, 128)] 0) eS m0 :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(a, 128)]) (hF.P + 8) 0).trans (BitVec.add_zero _)).symm,
      hh.trans (BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial

end

end ProverX64V3Clmul.Shim.Drop.Compiled
