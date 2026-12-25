module

public import ProverX64V3Clmul.DropGlue.Execution.Exec
public import ProverX64V3Clmul.DropGlue.Run.Glue
public import ProverX64V3Clmul.Shim.Drop.Trace.Glue
public import ProverAsm.Heavy

/-!
# `drop_glue::<Execution>` meets `ExecutionDropSpec` (x86-64)

The drop frees, in order, the addresses `executionFree` lists: the pages, the pages' buffer,
`unconstrained_reads`' buffer, then the `Trace`'s, by a tail call of `drop_glue::<Trace>`, whose
contract with the hole left alone, `TraceDropSpecH`, is a hypothesis. The caller names the blocks `bl`
at those addresses, so the blocks given back are always a prefix of `bl`, `bl.take n`. The pages'
boxes lie in the pages' buffer (`pages_blk`, from `VecOk`), which the drop frees after them.

`Shim.Drop.Run` proves the frame, the calls of `free` and the end; this module adds the tail call of
a drop (`drop_done`), the registers the run keeps (`Inv`), the pages' loop (`loop_spec`), a `Vec`'s
buffer (`xvec_step`) and the end (`end_step`), and assembles `executionDrop_spec`.
-/

namespace ProverX64V3Clmul.DropGlue.Execution

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (tF nS nEnv match_n Runs Same cz tz cz_eval tz_eval wordOf_lt8 take_next
  take_all vecFree_zero vecFree_ne kept_of_same bytes_of_wordAt upToL upToL_zero upToL_succ upToL_prefix
  not_mem_take)
open ProverX64V3Clmul.Execute.ExecuteExecutionExecution (entryLabel)

/-! ## The tail call of a drop -/

public section
variable [Host] {F : Fr} {rt : Runtime} {S : Nat} {σ : RtState} {objs all : List Blk} {m0 mp : MachineData}
  {d : List Blk} {st : MachineState}

/-- **The epilogue's tail call of a drop** whose contract (`GlueSpecH`, `St` bytes of stack) gives back
the last blocks `dsC`, on its value at `c`, inside the objects, the hole left alone: `Done`. -/
theorem drop_done (V : Pre F rt S σ objs all m0) (P : Pushed F rt S σ m0 mp) (hdk : DfKept)
    {entry : Label} {size : Nat} {ok : DataMem → BitVec 64 → Prop}
    {free : DataMem → BitVec 64 → List (BitVec 64)} {reads : DataMem → BitVec 64 → List HeapBlock}
    {St : Nat} (hcallee : GlueSpecH entry size ok free reads rt St) (hSt : St ≤ S + F.P + 8)
    {dsC : List Blk} (hall : d ++ dsC = all) (B : Tail F rt S σ all m0 mp d st) {rest : List Blk}
    {S0 SC : SState} {bC : List Directive} {kC : Nat} {e : Sym}
    (hk : bC.IsInfixAt Host.prog kC) (hx : exec bC S0 = some (SC, .jump entry))
    (hwf : (frameEnv m0 st.data (F.P + 8) rest).WF)
    (hm : Match (frameEnv m0 st.data (F.P + 8) rest) S0 st.data)
    (hmem : SC.mem = []) (hrsp : SC.reg .rsp = some (.ptr 0 ((F.P + 8 + 0 : Nat) : Int)))
    (hsv : ∀ x ∈ F.saved, SC.reg x.1 = some (.load 0 x.2 8)) (hcov : Cover F m0 st SC)
    (hrdi : SC.reg .rdi = some e) {c : BitVec 64} (he : e.eval (frameEnv m0 st.data (F.P + 8) rest) = c)
    (hnw : NoWrap c size) (hga : GotApart c size)
    (hin : ∀ i < size, ∃ o ∈ objs, InRange o.1 o.2 (c + BitVec.ofNat 64 i))
    (hok : ok st.data.dmem c) (hmap : dsC.map (·.1) = free st.data.dmem c) (hpos : ∀ b ∈ dsC, 0 < b.2)
    (hreads : ∀ r ∈ reads st.data.dmem c, ∃ b ∈ dsC, Within r.1 r.2 b.1 b.2)
    (hpc : st.pc = Host.addrOf kC) :
    Eventually (step1 Host.exe) (Done F rt S σ all m0) st := by
  have := V.T; have := V.top
  have hpfx : d <+: all := B.pfx
  obtain ⟨hret, -⟩ := B.frame_words V P
  obtain ⟨σ', hf0, hl0⟩ := B.frame0 V P
  refine df_then hdk (exec_at (R := fun st' ↦ Match (frameEnv m0 st.data (F.P + 8) rest) SC st'.data ∧
      PcOk (frameEnv m0 st.data (F.P + 8) rest) (.jump entry) (Host.addrOf (kC + bC.length)) st')
    hk hx hwf (fun _ h ↦ by cases h) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hd2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq hwf hmem
  have ersp : rspOf st2.data = rspOf m0 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    exact (frame_rsp (rest := rest) (F.P + 8) 0).trans (BitVec.add_zero _)
  have erdi : reg st2.data .rdi = c := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi, he]
  have hf2 := hf0.congr hd2
  -- The callee's stack lies in the drop's.
  have hscr : ∀ p, scratchRet st2.data St p → scratchRet m0 (S + F.P + 8) p := fun p h ↦ by
    rw [scratchRet_iff (by rw [ersp]; omega) (by rw [ersp]; omega), ersp] at h
    rw [scratchRet_iff V.T V.top]
    omega
  have hpre : RtPre rt St σ' st2.data := RtPre.of_frame V.pre hf2 ersp hSt fun a h ↦ V.blocks_off hpfx h
  -- An object's byte: none of `σ'`'s, off the stack, mapped.
  have hobj : ∀ q, (∃ o ∈ objs, InRange o.1 o.2 q) → ¬ σ'.own q ∧ ¬ scratchRet m0 (S + F.P + 8) q ∧
      (st2.data.dmem.get? q).isSome = true := fun q ⟨o, ho, hq⟩ ↦ by
    obtain ⟨h1, h2, h3⟩ := V.obj_off ho hq
    refine ⟨fun hown ↦ ?_, h2, by rw [hd2]; exact B.kept P q h3⟩
    rcases hf0.2.2.2.2.1 q hown with h | h | h
    · exact h1 h
    · exact not_isNone_of_isSome h3 h
    · exact V.obj_not_blocks hpfx ho hq h
  have hball : ∀ b ∈ dsC, b ∈ all := fun b hb ↦ hall ▸ List.mem_append_right _ hb
  have hnd : dsC.Nodup := (hall ▸ V.nodup : (d ++ dsC).Nodup).sublist (List.sublist_append_right _ _)
  have hlive : ∀ b ∈ dsC, b ∈ σ'.live := fun b hb ↦ by
    rw [hl0]
    exact mem_eraseAll (V.live b (hball b hb)) (notin_of_pfx ⟨[], by rw [List.append_nil, hall]⟩ V.nodup hb)
  have hGP : GluePre rt St σ' [(c, size)] (free st.data.dmem c) (reads st.data.dmem c) dsC st2.data := by
    refine ⟨hpre, hdf2.trans B.df, fun q hq ↦ ?_, fun o ho ↦ ?_, hmap, hnd, fun b hb ↦ ⟨hlive b hb, hpos b hb⟩,
      fun b hb i hi ↦ ⟨fun o ho h ↦ ?_, fun h ↦ (V.blocks b (hball b hb) i hi).1 (hscr _ h)⟩, hreads⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨fun i hi ↦ (hobj _ (hin i hi)).2.2, hnw,
        fun i hi ↦ ⟨(hobj _ (hin i hi)).1, fun h ↦ (hobj _ (hin i hi)).2.1 (hscr _ h)⟩⟩
    · rw [List.mem_singleton] at ho
      subst ho
      exact hga
    · rw [List.mem_singleton] at ho
      subst ho
      obtain ⟨e', hi'⟩ := inRange_eq_add h
      obtain ⟨o', ho', hq'⟩ := hin _ hi'
      rw [← e'] at hq'
      exact (V.blocks b (hball b hb) i hi).2 o' ho' hq'
  simp only [PcOk] at hpc2
  refine Eventually.bind (Spec.apply (hcallee σ' dsC) hpc2
    ⟨by rw [erdi, hd2]; exact hok, by rw [erdi, hd2]; exact hGP⟩)
    fun st3 ⟨hpc3, hrsp3, ⟨σ'', hpost, hl3, hdf3⟩, hk3⟩ ↦ .done _ ?_
  refine ⟨?_, ?_, ⟨σ'', RtPost.of_frame
      (fun r hr ↦ (hpost.1.1 r hr).trans (B.saved_of V P hm2 hsv hcov r hr))
      ((hf2.trans (Frame.of_post hpost)).mono (fun q hq ↦ ?_) fun q hq ↦ ?_) (fun _ h ↦ h), ?_, hdf3⟩,
    (P.hole0 V).trans ((B.hole.trans fun p _ hn ↦ by rw [hd2]; exact hn).trans hk3)⟩
  · rw [hpc3]
    exact retOf_congr ersp fun j hj ↦ by rw [hd2]; exact hret j hj
  · rw [hrsp3, ersp]
  · rcases hq with hq | hq
    · exact hq
    · rw [scratch_iff (by rw [ersp]; omega), ersp] at hq
      rw [scratch_iff (by omega)]
      omega
  · rcases hq with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
    · exact ⟨b, hpfx.subset hb, h⟩
    · exact ⟨b, hball b hb, h⟩
  · rw [hl3, hl0, ← hall, eraseAll_append]

end

/-! ## The run's environments -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData} {bl : List Blk}

/-- The `Execution`'s region, the drop's one object. -/
abbrev tObj (m0 : MachineData) : List Blk := [(reg m0 .rdi, 264)]

/-- The environment after the pushes: the frame, the `Execution` and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (reg m0 .rdi, 264), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- The environment of a page's slot at `q`. -/
abbrev pEnv [Kraken.Labels] (m0 m : MachineData) (q : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (q, 8)] (fun _ ↦ 0) 0

/-- The environment of the frame alone, `ret` a call's return address. -/
abbrev cEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0] (fun _ ↦ 0) ret

/-- The pages' buffer. -/
abbrev pgP (m0 : MachineData) : BitVec 64 := ptrOf m0.dmem (reg m0 .rdi) 1

/-- The number of pages. -/
abbrev pgN (m0 : MachineData) : Nat := fieldOf m0.dmem (reg m0 .rdi) 2

/-- Page `i`'s box's slot in the buffer. -/
abbrev slot (m0 : MachineData) (i : Nat) : BitVec 64 := pgP m0 + BitVec.ofNat 64 (8 * i)

/-- The first `i` pages' boxes. -/
def pgL (m0 : MachineData) (i : Nat) : List (BitVec 64) := upToL (fun j ↦ [ptrOf m0.dmem (slot m0 j) 0]) i

/-- **The run's invariant**: `Tail` with the first `n` blocks given back, the `Execution` in RBX, RBP
kept. -/
structure Inv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (n : Nat)
    (st : MachineState) : Prop where
  tail : Tail tF rt S σ bl m0 mp (bl.take n) st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

omit [Host] in
theorem sl_len {a n : Nat} (h : a + n ≤ xCode.length) : (sl a n).length = n := by
  simp only [sl, List.length_take, List.length_drop]
  omega

theorem sl_in {a n : Nat} (hp : Placed xCode k) (h : a + n ≤ xCode.length) (hn : 0 < n) :
    (sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sl a n).IsInfixAt xCode a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

omit [Host] in
theorem fieldOf_off (d : DataMem) (a : BitVec 64) (o k : Nat) :
    fieldOf d (a + BitVec.ofNat 64 o) k = wordOf d (a + BitVec.ofNat 64 (o + 8 * k)) 8 := by
  rw [fieldOf, add_add_ofNat]

section
variable (V : Pre tF rt S σ (tObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
include V

omit V [Host] in
theorem tObj_mem : (reg m0 .rdi, 264) ∈ tObj m0 := List.mem_singleton_self _

theorem tWithin {o n : Nat} (h : o + n ≤ 264) (hn : 0 < n) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) 264 :=
  within_add (V.obj _ tObj_mem).2.1 h hn

theorem got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

theorem tEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) (ret : BitVec 64) : (tEnv m0 m ret).WF := by
  have hW : Within (reg m0 .rdi) 264 (reg m0 .rdi) 264 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := V.area_obj (st := ⟨m, 0⟩) hk tObj_mem hW (by decide)
  have hg := V.area_got (st := ⟨m, 0⟩) hk
  refine wf_of_list (fun x hx ↦ ?_)
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ho.1
    · exact hg.1
  · rcases List.mem_cons.mp he with rfl | he
    · exact ho.2
    · rw [List.mem_singleton] at he
      subst he
      exact hg.2
  · rw [List.mem_singleton] at he
    subst he
    exact V.apart_og tObj_mem hW (by simp)

/-- A page's slot's environment is well formed. -/
theorem pEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) {b : Blk} (hb : b ∈ bl) {q : BitVec 64}
    (hq : Within q 8 b.1 b.2) : (pEnv m0 m q).WF := by
  have ha := V.area_blk (st := ⟨m, 0⟩) hk hb hq (by decide)
  refine wf_of_list (fun x hx ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ha.1
  · rw [List.mem_singleton] at he
    subst he
    exact ha.2

theorem cEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) (ret : BitVec 64) : (cEnv m0 m ret).WF :=
  wf_of_list (fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩)
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

omit V in
theorem match_t {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 .rbx = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv m0 m ret) tS m := by
  have hm := match_ofMachine (m := m) (regions := [frm tF m0, (reg m0 .rdi, 264), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [56, 264, 8])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using hg i hi

omit V in
theorem match_p {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) {q : BitVec 64}
    (hq : pA.eval (pEnv m0 m q) = q) : Match (pEnv m0 m q) pS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial
    ⟨hq.trans (BitVec.add_zero _).symm, trivial⟩

omit V in
theorem match_c {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (h13 : m.regs.get64 .r13 = (Kraken.label! "free").toBitVec) (ret : BitVec 64) :
    Match (cEnv m0 m ret) cS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, h13, trivial⟩ trivial trivial trivial

section
variable {n : Nat} {st : MachineState}

include P in
theorem Inv.got (I : Inv rt S σ bl m0 mp n st) : ∀ i < 8, st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (I.tail.get_got V P hi).trans ((got0 V) i hi)

include P in
theorem Inv.match_t (I : Inv rt S σ bl m0 mp n st) (ret : BitVec 64) : Match (tEnv m0 st.data ret) tS st.data :=
  ProverX64V3Clmul.DropGlue.Execution.match_t I.tail.rsp I.rbx (I.got V P) ret

include P in
/-- Field `f` of the value at offset `o` of the `Execution`, at a state of the run. -/
theorem Inv.fload (I : Inv rt S σ bl m0 mp n st) {o f : Nat} (ho : o + 8 * f + 8 ≤ 264) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 (o + 8 * f) 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) f) := by
  have hW := (tWithin V) ho (by decide)
  rw [fieldOf_off]
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P tObj_mem hW⟩
  exact (V.area_obj (I.tail.kept P) tObj_mem hW (by decide)).1.1

end
end

/-! ## The pages' buffer -/

section
variable (V : Pre tF rt S σ (tObj m0) bl m0)
  (hA : bl.map (·.1) = executionFree m0.dmem (reg m0 .rdi)) (hok : ExecutionOk m0.dmem (reg m0 .rdi))
  (hpos : ∀ b ∈ bl, 0 < b.2)
  (hreads : ∀ r ∈ executionReads m0.dmem (reg m0 .rdi), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)

omit [Host] in
/-- The drop's addresses: the pages', the pages' buffer, `unconstrained_reads`' buffer, the `Trace`'s. -/
theorem executionFree_eq (m0 : MachineData) :
    executionFree m0.dmem (reg m0 .rdi) = pgL m0 (pgN m0) ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) ++
      vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 32) ++ traceFree m0.dmem (reg m0 .rdi + 56#64) := by
  rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _]
  rfl

omit [Host] in
theorem pfx3 {α : Type} (A B C D : List α) : A ++ B <+: A ++ B ++ C ++ D :=
  ⟨C ++ D, by simp only [List.append_assoc]⟩

include V hA hok hpos hreads in
/-- **The block that holds the pages' boxes**, when there are pages: the pages' buffer `bo`, the block
after the pages', in none of the blocks given back before. -/
theorem pages_blk (hn : 0 < pgN m0) :
    ∃ bo r, bl.take (pgL m0 (pgN m0)).length ++ bo :: r = bl ∧ bo.1 = pgP m0 ∧
      Within (pgP m0) (8 * pgN m0) bo.1 bo.2 ∧ ∀ i ≤ pgN m0, bo ∉ bl.take (pgL m0 i).length := by
  have hcap : fieldOf m0.dmem (reg m0 .rdi) 0 ≠ 0 := by
    have h : pgN m0 ≤ fieldOf m0.dmem (reg m0 .rdi) 0 := hok.1
    omega
  have hpfx : pgL m0 (pgN m0) ++ [pgP m0] <+: executionFree m0.dmem (reg m0 .rdi) := by
    have e : pgL m0 (pgN m0) ++ [pgP m0] = pgL m0 (pgN m0) ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) := by
      rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _, vecFree_ne hcap]
    rw [e, executionFree_eq]
    exact pfx3 _ _ _ _
  obtain ⟨bo, r, he, h1, -⟩ := take_next hA hpfx
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hne : fieldOf m0.dmem (reg m0 .rdi) 2 ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hmem : (pgP m0, 8 * pgN m0) ∈ executionReads m0.dmem (reg m0 .rdi) :=
    List.mem_append_left _ (by
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact List.mem_singleton_self _)
  obtain ⟨b, hb, hW⟩ := within_seg (seg := [bo]) (x := pgP m0) (n := 8 * pgN m0) V.pre.2.2.1.2.1 V.live hpos
    (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hbo) (by omega)
    (by rw [List.map_singleton, h1]; exact List.mem_singleton_self _) (hreads _ hmem)
  rw [List.mem_singleton] at hb
  subst hb
  refine ⟨b, r, he, h1, hW, fun i hi ↦ not_mem_take V.nodup ?_ he⟩
  exact (show pgL m0 i <+: pgL m0 (pgN m0) from upToL_prefix _ hi).length_le


end

/-! ## The pages' loop, a `Vec`'s buffer -/

section
variable (hp : Placed xCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre tF rt S σ (tObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
  (hA : bl.map (·.1) = executionFree m0.dmem (reg m0 .rdi)) (hok : ExecutionOk m0.dmem (reg m0 .rdi))
  (hpos : ∀ b ∈ bl, 0 < b.2)
  (hreads : ∀ r ∈ executionReads m0.dmem (reg m0 .rdi), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)

theorem match_n' {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) :
    Match (cEnv m0 m 0) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

omit [Host] in
theorem pgL_succ (m0 : MachineData) (i : Nat) : pgL m0 (i + 1) = pgL m0 i ++ [ptrOf m0.dmem (slot m0 i) 0] :=
  upToL_succ _ i

omit [Host] in
theorem pgL_pfx (m0 : MachineData) : pgL m0 (pgN m0) <+: executionFree m0.dmem (reg m0 .rdi) := by
  rw [executionFree_eq]
  exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

/-- **In the pages' loop**, at page `i`: `Inv` with the pages before `i` given back, R12 `i`, R13 `free`,
R14 the pages' buffer, R15 their number. -/
structure LoopInv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (i : Nat)
    (st : MachineState) : Prop extends Inv rt S σ bl m0 mp (pgL m0 i).length st where
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i
  r13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec
  r14 : st.data.regs.get64 .r14 = pgP m0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (pgN m0)
  il : i < pgN m0

/-- The pages given back, at the capacity's test (`20`). -/
abbrev LoopDone (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (k : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 20) ∧ Inv rt S σ bl m0 mp (pgL m0 (pgN m0)).length st ∧
    st.data.regs.get64 .r14 = pgP m0

include hp hdk hfree hSf V P hA hok hpos hreads in
/-- **The pages' loop**, from page `i` on: every page's box given back. -/
theorem loop_spec : ∀ n i st, pgN m0 - i = n → LoopInv rt S σ bl m0 mp i st → st.pc = Host.addrOf (k + 14) →
    Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k) st := by
  obtain ⟨hlen, -, l14, l20, -, -, -, -, hpage, hcall, hnext, -⟩ := execChk
  have hN : pgN m0 < 2 ^ 64 := wordOf_lt8 _ _
  intro n
  induction n with
  | zero => intro i st hn L; exact absurd L.il (by omega)
  | succ n ih =>
  intro i st hn L hpc
  have hil := L.il
  obtain ⟨bo, r, he, -, hW, hbod⟩ := pages_blk V hA hok hpos hreads (by omega)
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hbod' : bo ∉ bl.take (pgL m0 i).length := hbod i (by omega)
  have hnw := (V.blk hbo).2.2
  have hq : Within (slot m0 i) 8 bo.1 bo.2 := by
    have h1 := within_add (hW.noWrap hnw) (n := 8) (o := 8 * i) (by omega) (by decide)
    show Within (pgP m0 + BitVec.ofNat 64 (8 * i)) 8 bo.1 bo.2
    unfold Within at h1 hW ⊢
    omega
  have hq0 : Within (slot m0 i + BitVec.ofNat 64 0) 8 bo.1 bo.2 := by
    rw [show slot m0 i + BitVec.ofNat 64 0 = slot m0 i from BitVec.add_zero _]
    exact hq
  -- Page `i`'s box loaded, the index moved on (`14`).
  obtain ⟨S1, x1, hx1, rfl, hmem1, hsame1, hrdi1, h12'⟩ := hpage
  have hpA : pA.eval (pEnv m0 st.data (slot m0 i)) = slot m0 i := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, L.r14, L.r12]
    show pgP m0 + BitVec.ofNat 64 i * BitVec.ofNat 64 8 = pgP m0 + BitVec.ofNat 64 (8 * i)
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have hm := match_p (m0 := m0) L.tail.rsp hpA
  refine L.tail.write V P hdk (sl_in hp (by omega) (by decide)) hx1 (fun l h ↦ by cases h)
    ((pEnv_wf V) (L.tail.kept P) hbo hq) hm rfl rfl (fun w hw ↦ by rw [hmem1] at hw; cases hw)
    (hsame1 .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  have kp1 : ∀ r ∈ lRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame1 hr
  have hrdi : st1.data.regs.get64 .rdi = ptrOf m0.dmem (slot m0 i) 0 := by
    rw [hm1.regs .rdi _ hrdi1]
    show (pEnv m0 st.data (slot m0 i)).load 1 0 8 = BitVec.ofNat 64 (wordOf m0.dmem (slot m0 i + BitVec.ofNat 64 0) 8)
    exact LibcWitness.load_of_wordAt ⟨(V.area_blk (L.tail.kept P) hbo hq0 (by decide)).1.1,
      L.tail.wordOf_blk V P hbo hbod' hq0⟩
  have h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (i + 1) := by
    rw [hm1.regs .r12 _ h12']
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, L.r12]
    rw [BitVec.ofNat_add]
  -- The box given back (`17`).
  have hpre : pgL m0 i ++ [ptrOf m0.dmem (slot m0 i) 0] <+: executionFree m0.dmem (reg m0 .rdi) := by
    rw [← pgL_succ]
    exact (show pgL m0 (i + 1) <+: pgL m0 (pgN m0) from upToL_prefix _ (by omega)).trans (pgL_pfx m0)
  obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hA hpre
  have hT : bl.take (pgL m0 (i + 1)).length = bl.take (pgL m0 i).length ++ [b] := by rw [pgL_succ]; exact hbt
  obtain ⟨S2, x2, hx2, rfl, hmem2, hrsp2, hkeep2, hrdi2⟩ := hcall
  have hm1' := match_c (m0 := m0) B1.rsp ((kp1 .r13 (by simp)).trans L.r13)
    (Host.addrOf (k + 17 + (sl 17 1).length)).toBitVec
  refine B1.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx2 ((cEnv_wf V) (B1.kept P) _) rfl hm1' rfl rfl
    hmem2 hrsp2 hkeep2 hrdi2 (by show st1.data.regs.get64 .rdi = b.1; rw [hb1]; exact hrdi)
    (by rw [hpc1, sl_len (by omega)]) (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩ fun st3 B3 hpc3 hsv3 _ ↦ ?_
  -- The index's test (`18`).
  obtain ⟨S4, x4, hx4, rfl, hmem4, hsame4⟩ := hnext
  have hm3 := match_n' (m0 := m0) B3.rsp
  refine B3.test hdk (sl_in hp (by omega) (by decide)) hx4 ((cEnv_wf V) (B3.kept P) 0) hm3 rfl hmem4
    (hsame4 .rsp (by simp)) (by rw [hpc3, sl_len (by omega)]) fun st4 B4 hm4 _ hpc4 ↦ ?_
  have e4 : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], st4.data.regs.get64 r = st3.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm3 hm4 hsame4 hr
  have k4 : ∀ r, r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] → r ∈ lRegs → calleeSaved r = true →
      st4.data.regs.get64 r = st.data.regs.get64 r := fun r h4 hr hc ↦ by
    rw [e4 r h4, hsv3.1 r hc, kp1 r hr]
  have h12' : st4.data.regs.get64 .r12 = BitVec.ofNat 64 (i + 1) :=
    (e4 .r12 (by simp)).trans ((hsv3.1 .r12 rfl).trans h12)
  have h15' : st4.data.regs.get64 .r15 = BitVec.ofNat 64 (pgN m0) := (k4 .r15 (by simp) (by simp) rfl).trans L.r15
  have hc : (SBool.not (.cmp .eq .W64 (.reg .r15) (.reg .r12))).eval (cEnv m0 st3.data 0) =
      decide (i + 1 ≠ pgN m0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, ← e4 .r12 (by simp),
      ← e4 .r15 (by simp), h12', h15']
    by_cases h : i + 1 = pgN m0
    · simp [h]
    · have : BitVec.ofNat 64 (pgN m0) ≠ BitVec.ofNat 64 (i + 1) := fun e ↦ h (by
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (by omega)] at this
        omega)
      simp [h, this]
  rw [hc, sl_len (by omega)] at hpc4
  have I4 : Inv rt S σ bl m0 mp (pgL m0 (i + 1)).length st4 :=
    ⟨by rw [hT]; exact B4, (k4 .rbx (by simp) (by simp) rfl).trans L.rbx, (k4 .rbp (by simp) (by simp) rfl).trans L.rbp⟩
  by_cases hend : i + 1 = pgN m0
  · simp only [hend, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
    refine .done _ ⟨hpc4.trans (congrArg Host.addrOf (by omega)), ?_, (k4 .r14 (by simp) (by simp) rfl).trans L.r14⟩
    rw [← hend]
    exact I4
  · simp only [ne_eq, hend, not_false_eq_true, decide_true, ↓reduceIte] at hpc4
    exact ih (i + 1) st4 (by omega)
      { toInv := I4
        r12 := h12'
        r13 := (k4 .r13 (by simp) (by simp) rfl).trans L.r13
        r14 := (k4 .r14 (by simp) (by simp) rfl).trans L.r14
        r15 := h15'
        il := by omega } (by rw [hpc4]; exact hp.label l14)

include hp hdk hfree hSf V P hA in
/-- **A `Vec`'s buffer** (the `Vec` at `o` of the `Execution`), from its test at `it`: given back if its
capacity is not zero, by the call at `ic`; on to `nx`. -/
theorem xvec_step {o it ic nx : Nat} {lbl : Label} {e : Sym} (ho : o + 16 ≤ 264) (hlen : ic + 2 ≤ xCode.length)
    (hit : it + 3 = ic) (hic : ic + 2 = nx) (hl : xCode[nx]? = some (.label lbl))
    (htest : Runs (sl it 3) tS fun S' x ↦ x = .cond (cz o) lbl ∧ S'.mem = [] ∧ Same xRegs tS S')
    (hcall : Runs (sl ic 2) tS fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
      S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some e)
    {pre : List (BitVec 64)}
    (hpre : pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: executionFree m0.dmem (reg m0 .rdi))
    (st : MachineState) (I : Inv rt S σ bl m0 mp pre.length st) (hpc : st.pc = Host.addrOf (k + it))
    (he : ∀ st1 : MachineState, Inv rt S σ bl m0 mp pre.length st1 →
      st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 → ∀ ret,
        e.eval (tEnv m0 st1.data ret) = ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + nx) ∧
      Inv rt S σ bl m0 mp (pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st' ∧
      st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) st := by
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := I.match_t V P 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ xRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp pre.length st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := kp .r14 (by simp)
  have e0 : (tEnv m0 st.data 0).load 1 o 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0) := I.fload V P (f := 0) (by omega) 0
  rw [cz_eval e0 (wordOf_lt8 _ _), sl_len (by omega), Nat.add_assoc, hit] at hpc1
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    refine .done _ ⟨by rw [hpc1]; exact hp.label hl, ?_, h14⟩
    rw [vecFree_zero hz, List.append_nil]
    exact I1
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hpre' : pre ++ [ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 1] <+: executionFree m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz]
      exact hpre
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hA hpre'
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hcall
    refine B1.call V P hdk hSf hfree (sl_in hp hlen (by decide)) hx' ((tEnv_wf V) (B1.kept P) _) rfl
      (I1.match_t V P _) rfl rfl hmem' hrsp' hkeep' hrdi' (by rw [hb1]; exact he st1 I1 h14 _) hpc1 (r := rr)
      ⟨[], by rw [List.append_nil, hbe]⟩ fun st3 B3 hpc3 hsv3 _ ↦ .done _ ⟨?_, ?_, (hsv3.1 .r14 rfl).trans h14⟩
    · rw [hpc3, sl_len hlen, Nat.add_assoc, hic]
    · rw [vecFree_ne hz]
      exact ⟨by rw [hbt]; exact B3, (hsv3.1 .rbx rfl).trans I1.rbx, (hsv3.1 .rbp rfl).trans I1.rbp⟩

end

/-! ## The contract -/

section

/-- The drop's precondition from `ExecutionDropSpec`'s, its stack `S - 48` for its calls. -/
theorem pre_of {S : Nat} (hS : 48 ≤ S)
    (h : GluePre rt S σ [(reg m0 .rdi, 264)] (executionFree m0.dmem (reg m0 .rdi))
      (executionReads m0.dmem (reg m0 .rdi)) bl m0) :
    Pre tF rt (S - 48) σ (tObj m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  obtain ⟨hmap, hnw, hown⟩ := hobj _ List.mem_cons_self
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  rw [List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hnw, fun i hi ↦ by rw [eS]; exact hown i hi, hga _ List.mem_cons_self⟩

omit [Host] in
/-- **`ExecutionOk` is satisfiable**: it holds of memory reading `0` everywhere (an empty
`Execution`: no pages, empty `Rows`). -/
theorem executionOk_empty (a : BitVec 64) : ExecutionOk (∅ : DataMem) a :=
  ⟨by simp [VecOk, fieldOf, wordOf], RowSet.rowSetOk_empty _⟩

/-- **`drop_glue::<Execution>` meets `ExecutionDropSpec`**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 48` bytes of stack and `drop_glue::<Trace>`'s with the hole left alone (`TraceDropSpecH`, the
tail call's) with `St ≤ S`. -/
theorem executionDrop_spec (hp : Placed xCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S)
    {St : Nat} (htr : TraceDropSpecH rt St) (hSt : St ≤ S) : ExecutionDropSpec rt S := by
  intro σ bl m0 ⟨hok, hpre⟩
  have V := pre_of (by omega) hpre
  have hA : bl.map (·.1) = executionFree m0.dmem (reg m0 .rdi) := hpre.2.2.2.2.1
  have hpos : ∀ b ∈ bl, 0 < b.2 := fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2
  have hreads := hpre.2.2.2.2.2.2.2.2
  have hSf : Sf ≤ S - 48 := by omega
  have eSS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  obtain ⟨hlen, l0, -, l20, l25, l30, hent, h11, -, -, -, h20, h23, h25, h28, h30⟩ := execChk
  rw [hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done tF rt (S - 48) σ bl m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost⟩
  let a := reg m0 .rdi
  -- The prologue (`0` to `10`): the pushes, the `Execution` in RBX, the pages' buffer and number.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrbx1, hrbp1, h14', h15'⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm tF m0, (reg m0 .rdi, 264)] (fun _ ↦ 0) 0
  have hW8 := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) tObj_mem (tWithin (o := 8) (n := 8) V (by decide) (by decide))
    (by decide)
  have hW16 := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) tObj_mem (tWithin (o := 16) (n := 8) V (by decide) (by decide))
    (by decide)
  have hT : Within (reg m0 .rdi) 264 (reg m0 .rdi) 264 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hTa := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) tObj_mem hT (by decide)
  have hwf : env0.WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (fun _ h ↦ h), V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 264)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e8 : env0.load 1 8 8 = pgP m0 := LibcWitness.load_of_wordAt ⟨hW8.1.1, rfl⟩
  have e16 : env0.load 1 16 8 = BitVec.ofNat 64 (pgN m0) := LibcWitness.load_of_wordAt ⟨hW16.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (tz 16) ProverX64V3Clmul.Execute.ExecuteExecutionExecution.label_3)
        (Host.addrOf (k + 0 + (sl 0 11).length)) st)
    (sl_in hp (by omega) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv rt (S - 48) σ bl m0 st1.data (pgL m0 0).length st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩,
      by rw [hm1.regs .rbx _ hrbx1]; exact BitVec.add_zero _, by rw [hm1.regs .rbp _ hrbp1]; rfl⟩
  have h14 : st1.data.regs.get64 .r14 = pgP m0 := by rw [hm1.regs .r14 _ h14']; exact e8
  have h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (pgN m0) := by rw [hm1.regs .r15 _ h15']; exact e16
  simp only [PcOk] at hpc1
  rw [tz_eval e16 (wordOf_lt8 _ _), sl_len (by omega)] at hpc1
  -- The pages (`11` to `19`).
  have hloop : Eventually (step1 Host.exe) (LoopDone rt (S - 48) σ bl m0 st1.data k) st1 := by
    by_cases hz : pgN m0 = 0
    · simp only [hz, decide_true, ↓reduceIte] at hpc1
      refine .done _ ⟨by rw [hpc1]; exact hp.label l20, ?_, h14⟩
      rw [hz]
      exact I0
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
      obtain ⟨S2, x2, hx2, rfl, hmem2, hsame2, h12'', h13''⟩ := h11
      have hm := I0.match_t V P 0
      refine I0.tail.write V P hdk (sl_in hp (by omega) (by decide)) hx2 (fun l h ↦ by cases h)
        ((tEnv_wf V) (I0.tail.kept P) 0) hm rfl rfl (fun w hw ↦ by rw [hmem2] at hw; cases hw)
        (hsame2 .rsp (by simp)) (by rw [hpc1]) fun st2 B2 hm2 _ hpc2 ↦ ?_
      simp only [PcOk] at hpc2
      have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r :=
        fun r hr ↦ kept_of_same hm hm2 hsame2 hr
      exact loop_spec hp hdk hfree hSf V P hA hok hpos hreads _ 0 st2 rfl
        { toInv := ⟨B2, (kp .rbx (by simp)).trans I0.rbx, (kp .rbp (by simp)).trans I0.rbp⟩
          r12 := by rw [hm2.regs .r12 _ h12'']; rfl
          r13 := by rw [hm2.regs .r13 _ h13'']; rfl
          r14 := (kp .r14 (by simp)).trans h14
          r15 := (kp .r15 (by simp)).trans h15
          il := Nat.pos_of_ne_zero hz } (by rw [hpc2, sl_len (by omega)])
  have h0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  refine Eventually.bind hloop fun st2 ⟨hpc2, I2, h14'2⟩ ↦ ?_
  -- The pages' buffer (`20` to `24`), `unconstrained_reads`' (`25` to `29`).
  refine Eventually.bind (xvec_step hp hdk hfree hSf V P hA (o := 0) (it := 20) (ic := 23) (nx := 25) (by decide)
    (by omega) rfl rfl l25 h20 h23 (pre := pgL m0 (pgN m0))
    (by rw [executionFree_eq]; exact pfx3 _ _ _ _) st2 I2 hpc2
    fun st3 _ h ret ↦ by show st3.data.regs.get64 .r14 = _; rw [h, h14'2, h0]) fun st3 ⟨hpc3, I3, _⟩ ↦ ?_
  refine Eventually.bind (xvec_step hp hdk hfree hSf V P hA (o := 32) (it := 25) (ic := 28) (nx := 30) (by decide)
    (by omega) rfl rfl l30 h25 h28 (by rw [executionFree_eq]; exact List.prefix_append _ _) st3 I3 hpc3
    fun st4 I4 _ ret ↦ I4.fload V P (o := 32) (f := 1) (by decide) ret) fun st4 ⟨hpc4, I4, _⟩ ↦ ?_
  -- The tail call of `drop_glue::<Trace>` (`30`) on the `Trace` at `56`.
  let n := (pgL m0 (pgN m0) ++ vecFree m0.dmem (a + BitVec.ofNat 64 0) ++ vecFree m0.dmem (a + BitVec.ofNat 64 32)).length
  let c := reg m0 .rdi + 56#64
  have hnw := (V.obj _ tObj_mem).2.1
  have hW : Within c 208 (reg m0 .rdi) 264 := tWithin V (o := 56) (by decide) (by decide)
  have hdsmap : (bl.drop n).map (·.1) = traceFree m0.dmem c := by
    rw [List.map_drop, hA, executionFree_eq, List.drop_left' rfl]
  have hds : ∀ b ∈ bl.drop n, b ∈ bl := fun b hb ↦ List.mem_of_mem_drop hb
  have hdn : ∀ b ∈ bl.drop n, b ∉ bl.take n := fun b hb ↦
    notin_of_pfx ⟨[], by rw [List.append_nil, List.take_append_drop]⟩ V.nodup hb
  have hRseg : ∀ r ∈ rowSetReads m0.dmem c, ∃ b ∈ bl.drop n, Within r.1 r.2 b.1 b.2 := fun r hr ↦
    within_seg V.pre.2.2.1.2.1 V.live hpos hds (rowSetReads_mem hok.2 hr).1
      (by rw [hdsmap]; exact List.mem_append_left _ (rowSetReads_mem hok.2 hr).2)
      (hreads r (List.mem_append_right _ hr))
  have hagW : AgreeOn m0.dmem st4.data.dmem c 208 := fun i hi ↦
    I4.tail.get_obj V P tObj_mem (hW.inRange hnw hi)
  have hagR : ∀ r ∈ rowSetReads m0.dmem c, AgreeOn m0.dmem st4.data.dmem r.1 r.2 := fun r hr i hi ↦ by
    obtain ⟨b, hb, hWb⟩ := hRseg r hr
    exact I4.tail.get_blk V P (hds b hb) (hdn b hb) (hWb.inRange (V.blk (hds b hb)).2.2 hi)
  obtain ⟨hcf, hcr, hco⟩ := rowSet_congr (fun i hi ↦ hagW i (by omega)) hagR
  obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hbpC, hrdiC⟩ := h30
  have hcov : Cover tF m0 st4 SC := by
    refine Cover.of fun r hr ↦ ?_
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inr ⟨I4.rbp, hbpC⟩
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  refine drop_done V P hdk htr (by omega) (List.take_append_drop n bl) I4.tail
    (rest := [(reg m0 .rdi, 264), (gotAddr "free", 8)]) (sl_in hp (by omega) (by decide)) hxC
    ((tEnv_wf V) (I4.tail.kept P) 0) (I4.match_t V P 0) hmemC hrspC hsvC hcov hrdiC
    (c := c) (congrArg (reg m0 .rdi + ·) (by decide : BitVec.ofInt 64 56 = 56#64)) (hW.noWrap hnw)
    (fun l hl i hi h ↦ ?_) (fun i hi ↦ ⟨_, tObj_mem, hW.inRange hnw hi⟩) (hco.mpr hok.2) ?_
    (fun b hb ↦ hpos b (hds b hb)) (by rw [hcr]; exact hRseg) hpc4
  · obtain ⟨e', hi'⟩ := inRange_eq_add h
    exact (V.obj _ tObj_mem).2.2.2 l hl i hi (by rw [e']; exact hW.inRange hnw hi')
  · show _ = rowSetFree st4.data.dmem c ++ vecFree st4.data.dmem (c + 192#64)
    rw [hcf, vecFree_congr (hagW.sub (o := 192) (m := 16) (by decide)) (Nat.le_refl _)]
    exact hdsmap

/-- **`drop_glue::<Execution>` meets `ExecutionDropSpec`**, placed at `k`, with `drop_glue::<Trace>`'s
second copy placed at `kt` (its contract with the hole left alone, `traceDropH_spec`, on the same
`S` bytes of stack: the tail call), using `free`'s contract with `Sf ≤ S - 48` bytes of stack. -/
theorem executionDrop_placed (hp : Placed xCode k) {kt : Nat}
    (htr : Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code kt) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : ExecutionDropSpec rt S :=
  executionDrop_spec hp hdk hfree hS (ProverX64V3Clmul.Shim.Drop.Trace.traceDropH_spec htr hdk hfree hS)
    (Nat.le_refl S)

end

end

#guard_axioms executionDrop_spec
#guard_axioms executionDrop_placed

end ProverX64V3Clmul.DropGlue.Execution
