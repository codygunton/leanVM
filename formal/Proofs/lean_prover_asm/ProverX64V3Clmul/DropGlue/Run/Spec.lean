module

public import ProverX64V3Clmul.DropGlue.Run.Exec
public import ProverX64V3Clmul.DropGlue.Run.Glue
public import ProverAsm.Heavy

/-!
# `drop_glue::<Run>` meets `RunDropSpec` (x86-64)

The drop frees, in order, the addresses `runFree` lists: the buffers of the `Vec`s at `0` and `24`,
the `RowSet`'s (through `drop_glue::<RowSet>`, whose contract with the hole left alone, `RowSetDropSpecH`,
is a hypothesis), then `prof`'s. The caller names the blocks `bl` at those addresses, so the blocks
given back are always a prefix of `bl`, `bl.take n`.

`Shim.Drop.Run` proves the frame, the calls and the end; this module adds the registers the run
keeps (`Inv`), a `Vec`'s buffer (`vec_tail`, `vec_step`), the `RowSet` (`rowSet_step`) and the end
(`end_step`), and assembles `runDrop_spec`.
-/

namespace ProverX64V3Clmul.DropGlue.Run

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz cz_eval wordOf_lt8 take_next take_all vecFree_zero vecFree_ne
  kept_of_same bytes_of_wordAt)
open ProverX64V3Clmul.Execute.ExecuteRunRun (entryLabel)

/-! ## The run's environments -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData} {bl : List Blk}

/-- The `Run`'s region, the drop's one object. -/
abbrev tObj (m0 : MachineData) : List Blk := [(reg m0 .rdi, 256)]

/-- The environment after the push: the frame, the `Run` and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm rF m0, (reg m0 .rdi, 256), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- **The run's invariant**: `Tail` with the first `n` blocks given back, the `Run` in RBX, the
callee-saved registers the drop does not push kept. -/
structure Inv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (n : Nat)
    (st : MachineState) : Prop where
  tail : Tail rF rt S σ bl m0 mp (bl.take n) st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  kept : ∀ r ∈ kRegs, st.data.regs.get64 r = m0.regs.get64 r

omit [Host] in
theorem kRegs_saved : ∀ r ∈ kRegs, calleeSaved r = true := by decide

omit [Host] in
theorem sl_len {a n : Nat} (h : a + n ≤ rCode.length) : (sl a n).length = n := by
  simp only [sl, List.length_take, List.length_drop]
  omega

theorem sl_in {a n : Nat} (hp : Placed rCode k) (h : a + n ≤ rCode.length) (hn : 0 < n) :
    (sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sl a n).IsInfixAt rCode a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

omit [Host] in
/-- Word `k` of the value at `a + o`. -/
theorem fieldOf_off (d : DataMem) (a : BitVec 64) (o k : Nat) :
    fieldOf d (a + BitVec.ofNat 64 o) k = wordOf d (a + BitVec.ofNat 64 (o + 8 * k)) 8 := by
  rw [fieldOf, add_add_ofNat]

section
variable (V : Pre rF rt S σ (tObj m0) bl m0) (P : Pushed rF rt S σ m0 mp)
include V

omit V [Host] in
theorem tObj_mem : (reg m0 .rdi, 256) ∈ tObj m0 := List.mem_singleton_self _

theorem tWithin {o n : Nat} (h : o + n ≤ 256) (hn : 0 < n) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) 256 :=
  within_add (V.obj _ tObj_mem).2.1 h hn

theorem got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

/-- The environment after the push is well formed. -/
theorem tEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) (ret : BitVec 64) : (tEnv m0 m ret).WF := by
  have hW : Within (reg m0 .rdi) 256 (reg m0 .rdi) 256 := ⟨Nat.le_refl _, Nat.le_refl _⟩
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

omit V in
theorem match_t {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 rF.P)
    (hb : m.regs.get64 .rbx = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv m0 m ret) tS m := by
  have hm := match_ofMachine (m := m) (regions := [frm rF m0, (reg m0 .rdi, 256), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [24, 256, 8])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using hg i hi

section
variable {n : Nat} {st : MachineState}

include P in
theorem Inv.got (I : Inv rt S σ bl m0 mp n st) : ∀ i < 8, st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (I.tail.get_got V P hi).trans ((got0 V) i hi)

include P in
theorem Inv.match_t (I : Inv rt S σ bl m0 mp n st) (ret : BitVec 64) : Match (tEnv m0 st.data ret) tS st.data :=
  ProverX64V3Clmul.DropGlue.Run.match_t I.tail.rsp I.rbx (I.got V P) ret

include P in
/-- A word of the `Run` at a state of the run: its entry value. -/
theorem Inv.tload (I : Inv rt S σ bl m0 mp n st) {o : Nat} (ho : o + 8 ≤ 256) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) := by
  have hW := (tWithin V) ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P tObj_mem hW⟩
  exact (V.area_obj (I.tail.kept P) tObj_mem hW (by decide)).1.1

include P in
/-- Field `f` of the value at offset `o` of the `Run`, at a state of the run. -/
theorem Inv.fload (I : Inv rt S σ bl m0 mp n st) {o f : Nat} (ho : o + 8 * f + 8 ≤ 256) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 (o + 8 * f) 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) f) := by
  rw [I.tload V P ho ret, fieldOf_off]

end
end

/-! ## The steps -/

section
variable (hp : Placed rCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre rF rt S σ (tObj m0) bl m0) (P : Pushed rF rt S σ m0 mp)
  (hA : bl.map (·.1) = runFree m0.dmem (reg m0 .rdi))

include hp hdk hfree hSf V P hA in
/-- **A `Vec`'s buffer after its test** (the `Vec` at `o` of the `Run`): given back if its capacity
is not zero, by the call at `ic`; on to `nx`. -/
theorem vec_tail {o ic nx : Nat} {lbl : Label} (ho : o + 16 ≤ 256) (hlen : ic + 2 ≤ rCode.length)
    (hic : ic + 2 = nx) (hl : rCode[nx]? = some (.label lbl))
    (hcall : Runs (sl ic 2) tS fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
      S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.load 1 (o + 8) 8))
    {pre : List (BitVec 64)}
    (hpre : pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: runFree m0.dmem (reg m0 .rdi))
    (st : MachineState) (I : Inv rt S σ bl m0 mp pre.length st)
    (hpc : st.pc = if fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0 then Kraken.label! lbl
      else Host.addrOf (k + ic)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + nx) ∧
      Inv rt S σ bl m0 mp (pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st') st := by
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0
  · simp only [hz, ↓reduceIte] at hpc
    refine .done _ ⟨by rw [hpc]; exact hp.label hl, ?_⟩
    rw [vecFree_zero hz, List.append_nil]
    exact I
  · simp only [hz, ↓reduceIte] at hpc
    have hpre' : pre ++ [ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 1] <+: runFree m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz]
      exact hpre
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hA hpre'
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hcall
    have hdv : (Sym.load 1 (o + 8) 8).eval (tEnv m0 st.data (Host.addrOf (k + ic + (sl ic 2).length)).toBitVec) =
        b.1 := by
      rw [hb1]
      exact I.fload V P (f := 1) (by omega) _
    refine I.tail.call V P hdk hSf hfree (sl_in hp hlen (by decide)) hx' ((tEnv_wf V) (I.tail.kept P) _) rfl
      (I.match_t V P _) rfl rfl hmem' hrsp' hkeep' hrdi' hdv hpc (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩
      fun st3 B3 hpc3 hsv3 _ ↦ .done _ ⟨?_, ?_⟩
    · rw [hpc3, sl_len hlen, Nat.add_assoc, hic]
    · rw [vecFree_ne hz]
      exact ⟨by rw [hbt]; exact B3, (hsv3.1 .rbx rfl).trans I.rbx,
        fun r hr ↦ (hsv3.1 r (kRegs_saved r hr)).trans (I.kept r hr)⟩

include hp hdk hfree hSf V P hA in
/-- **A `Vec`'s buffer**, from its test at `it`. -/
theorem vec_step {o it nt ic nx : Nat} {lbl : Label} (ho : o + 16 ≤ 256) (hlen : ic + 2 ≤ rCode.length)
    (hnt : it + nt = ic) (hnt0 : 0 < nt) (hic : ic + 2 = nx) (hl : rCode[nx]? = some (.label lbl))
    (htest : Runs (sl it nt) tS fun S' x ↦ x = .cond (cz o) lbl ∧ S'.mem = [] ∧ Same tRegs tS S')
    (hcall : Runs (sl ic 2) tS fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
      S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.load 1 (o + 8) 8))
    {pre : List (BitVec 64)}
    (hpre : pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: runFree m0.dmem (reg m0 .rdi))
    (st : MachineState) (I : Inv rt S σ bl m0 mp pre.length st) (hpc : st.pc = Host.addrOf (k + it)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + nx) ∧
      Inv rt S σ bl m0 mp (pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st') st := by
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := I.match_t V P 0
  refine I.tail.test hdk (sl_in hp (by omega) hnt0) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ tRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp pre.length st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx,
      fun r hr ↦ (kp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (I.kept r hr)⟩
  have e0 : (tEnv m0 st.data 0).load 1 o 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0) := I.fload V P (f := 0) (by omega) 0
  rw [cz_eval e0 (wordOf_lt8 _ _), sl_len (by omega), Nat.add_assoc, hnt] at hpc1
  refine vec_tail hp hdk hfree hSf V P hA ho hlen hic hl hcall hpre st1 I1 ?_
  rw [hpc1]
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0 <;> simp [hz]


include hp hdk V P hA in
/-- **The `RowSet` at `48`**, by the call of `drop_glue::<RowSet>` (`12`), whose contract gives back
its blocks: those at `rowSetFree`'s addresses, after the first `pre`. -/
theorem rowSet_step {Sc : Nat} (hrs : RowSetDropSpecH rt (Sc + 8)) (hSc : Sc + 8 ≤ S)
    (hpos : ∀ b ∈ bl, 0 < b.2) (hok : RowSetOk m0.dmem (reg m0 .rdi + 48#64))
    (hreads : ∀ r ∈ rowSetReads m0.dmem (reg m0 .rdi + 48#64), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)
    {pre : List (BitVec 64)}
    (hpre : pre ++ rowSetFree m0.dmem (reg m0 .rdi + 48#64) <+: runFree m0.dmem (reg m0 .rdi))
    (st : MachineState) (I : Inv rt S σ bl m0 mp pre.length st) (hpc : st.pc = Host.addrOf (k + 12)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 15) ∧
      Inv rt S σ bl m0 mp (pre ++ rowSetFree m0.dmem (reg m0 .rdi + 48#64)).length st') st := by
  obtain ⟨hlen, -, -, -, -, -, -, -, -, ⟨S', x, hx, rfl, hmem, hrsp, hkeep, hrdi⟩, -, -, -⟩ := runChk
  -- The `RowSet`'s blocks `seg`, after the first `pre.length`.
  let T := reg m0 .rdi + 48#64
  let n2 := pre.length
  let L := (rowSetFree m0.dmem T).length
  let seg := (bl.drop n2).take L
  have hseg_map : seg.map (·.1) = rowSetFree m0.dmem T := by
    obtain ⟨t, ht⟩ := hpre
    have h : bl.map (·.1) = pre ++ (rowSetFree m0.dmem T ++ t) := by rw [hA, ← ht, List.append_assoc]
    rw [List.map_take, List.map_drop, h, List.drop_left' rfl, List.take_left' rfl]
  have hsplit : bl.take n2 ++ seg ++ (bl.drop n2).drop L = bl := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hseg_sub : ∀ b ∈ seg, b ∈ bl := fun b hb ↦ List.mem_of_mem_drop (List.mem_of_mem_take hb)
  have hRseg : ∀ r ∈ rowSetReads m0.dmem T, ∃ b ∈ seg, Within r.1 r.2 b.1 b.2 := fun r hr ↦
    within_seg V.pre.2.2.1.2.1 V.live hpos hseg_sub (rowSetReads_mem hok hr).1
      (by rw [hseg_map]; exact (rowSetReads_mem hok hr).2) (hreads r hr)
  have hnw := (V.obj _ tObj_mem).2.1
  have hW : Within T 184 (reg m0 .rdi) 256 := tWithin V (o := 48) (by decide) (by decide)
  have hobjs : ∀ o ∈ [(T, 184)], NoWrap o.1 o.2 ∧ GotApart o.1 o.2 ∧
      ∀ i < o.2, ∃ o' ∈ tObj m0, InRange o'.1 o'.2 (o.1 + BitVec.ofNat 64 i) := by
    intro o ho
    rw [List.mem_singleton] at ho
    subst ho
    refine ⟨hW.noWrap hnw, fun l hl i hi h ↦ ?_, fun i hi ↦ ⟨_, tObj_mem, hW.inRange hnw hi⟩⟩
    obtain ⟨e, hi'⟩ := inRange_eq_add h
    exact (V.obj _ tObj_mem).2.2.2 l hl i hi (by rw [e]; exact hW.inRange hnw hi')
  -- What the callee reads, at its entry: the entry's values.
  have hrst : (rspOf st.data).toNat = (rspOf m0).toNat - 8 := by
    rw [I.tail.rsp]
    exact toNat_sub_of_le (by have := V.T; omega)
  have hslot : ∀ p, InRange (rspOf st.data - 8#64) 8 p → scratchRet m0 (S + rF.P + 8) p := fun p h ↦ by
    have := V.T
    have := V.top
    rw [inRange_num (by rw [toNat_sub_of_le (S := 8) (by omega), hrst]) (by omega)] at h
    rw [scratchRet_iff V.T V.top]
    omega
  have hX : ∀ m, Match (tEnv m0 st.data (Host.addrOf (k + 12 + (sl 12 3).length)).toBitVec) S' m →
      SameOutside st.data.dmem m.dmem (InRange (rspOf st.data - 8#64) 8) →
      GlueX RowSetOk rowSetFree rowSetReads T seg m := by
    intro m hmS hso
    have hag : ∀ p, (InRange (reg m0 .rdi) 256 p ∨ ∃ b ∈ seg, InRange b.1 b.2 p) →
        m.dmem.get? p = m0.dmem.get? p := by
      intro p hp'
      have hnot : ¬ InRange (rspOf st.data - 8#64) 8 p := fun hs ↦ by
        rcases hp' with h | ⟨b, hb, h⟩
        · exact (V.obj_off tObj_mem h).2.1 (hslot p hs)
        · exact V.blk_off (hseg_sub b hb) h (hslot p hs)
      rw [hso p hnot]
      rcases hp' with h | ⟨b, hb, h⟩
      · exact I.tail.get_obj V P tObj_mem h
      · exact I.tail.get_blk V P (hseg_sub b hb) (notin_of_pfx ⟨_, hsplit⟩ V.nodup hb) h
    have hagT : AgreeOn m0.dmem m.dmem T 184 := fun i hi ↦ hag _ (.inl (hW.inRange hnw hi))
    have hagR : ∀ r ∈ rowSetReads m0.dmem T, AgreeOn m0.dmem m.dmem r.1 r.2 := fun r hr i hi ↦ by
      obtain ⟨b, hb, hWb⟩ := hRseg r hr
      exact hag _ (.inr ⟨b, hb, hWb.inRange (V.blk (hseg_sub b hb)).2.2 hi⟩)
    obtain ⟨hf, hrd, hok'⟩ := rowSet_congr hagT hagR
    refine ⟨?_, hok'.mpr hok, by rw [hf]; exact hseg_map, fun b hb ↦ hpos b (hseg_sub b hb), by rw [hrd]; exact hRseg⟩
    show m.regs.get64 .rdi = _
    rw [hmS.regs .rdi _ hrdi]
    exact congrArg (reg m0 .rdi + ·) (by decide : BitVec.ofInt 64 48 = 48#64)
  refine I.tail.callDrop V P hdk (Fc := cF) (Sc := Sc) (by show Sc + 0 + 8 ≤ S; omega) cF_ok
    (X := GlueX RowSetOk rowSetFree rowSetReads T seg) (fun σc ↦ glue_callee hrs T seg σc) hobjs
    (List.pairwise_singleton _ _) (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) _) rfl
    (I.match_t V P _) rfl rfl hmem hrsp hkeep hpc (r := (bl.drop n2).drop L) ⟨[], by rw [List.append_nil, hsplit]⟩
    hX fun st3 B3 hpc3 hsv3 _ ↦ .done _ ⟨by rw [hpc3, sl_len (by omega)], ?_, (hsv3.1 .rbx rfl).trans I.rbx,
      fun r hr ↦ (hsv3.1 r (kRegs_saved r hr)).trans (I.kept r hr)⟩
  rw [List.length_append, List.take_add]
  exact B3

omit [Host] in
/-- `prof`'s test, against its capacity `w`: `0`, or `None` (`2 ^ 63` and above as a signed number). -/
theorem sle_eval [Kraken.Labels] {env : Env} {w : Nat} (hl : env.load 1 240 8 = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 64) : sle.eval env = decide (w = 0 ∨ 2 ^ 63 ≤ w) := by
  have hv : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have h1 : sle.eval env = ((BitVec.ofNat 64 w).msb || BitVec.ofNat 64 w == 0#64) := by
    simp [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl, show (0#64).signed = 0 from rfl]
  have h0 : (BitVec.ofNat 64 w == 0#64) = decide (w = 0) := by
    by_cases h : w = 0
    · subst h; rfl
    · have : BitVec.ofNat 64 w ≠ 0#64 := fun e ↦ h (by
        have := congrArg BitVec.toNat e
        rwa [hv, BitVec.toNat_ofNat] at this)
      rw [decide_eq_false h]
      exact beq_false_of_ne this
  rw [h1, h0, BitVec.msb_eq_decide, hv]
  by_cases h : w = 0 <;> simp [h]

include hp hdk hfree hSf V P hA in
/-- **The end** (`15`): `prof`'s buffer given back by a tail call of `free` (`17`) if it is `Some`
with a capacity, else the return (`20`). -/
theorem end_step {pre : List (BitVec 64)}
    (hpre : pre ++ optVecFree m0.dmem (reg m0 .rdi + 240#64) = runFree m0.dmem (reg m0 .rdi))
    (st : MachineState) (I : Inv rt S σ bl m0 mp pre.length st) (hpc : st.pc = Host.addrOf (k + 15)) :
    Eventually (step1 Host.exe) (Done rF rt S σ bl m0) st := by
  obtain ⟨hlen, -, -, -, l20, -, -, -, -, -, ⟨S', x, hx, rfl, hmem, hsame⟩, hcall, hret⟩ := runChk
  have hm := I.match_t V P 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ tRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp pre.length st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx,
      fun r hr ↦ (kp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (I.kept r hr)⟩
  have hcov : ∀ {Sx : SState}, (∀ r ∈ kRegs, Sx.reg r = some (.reg r)) → Cover rF m0 st1 Sx := by
    intro Sx hk
    refine Cover.of fun r hr ↦ ?_
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inr ⟨I1.kept _ (by simp [kRegs]), hk _ (by simp [kRegs])⟩
  let w := fieldOf m0.dmem (reg m0 .rdi + 240#64) 0
  rw [sle_eval (w := w) (I.fload V P (o := 240) (f := 0) (by decide) 0) (wordOf_lt8 _ _)] at hpc1
  by_cases hz : w = 0 ∨ 2 ^ 63 ≤ w
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hd : bl.take pre.length = bl := by
      have h := take_all hA
      rwa [← hpre, optVecFree, ite_eq_left_of_eq_true _ _ (eq_true hz), List.append_nil] at h
    have B1' := B1
    rw [hd] at B1'
    obtain ⟨SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hkR⟩ := hret
    exact ret_done V P hdk B1' (rest := [(reg m0 .rdi, 256), (gotAddr "free", 8)]) (sl_in hp (by omega) (by decide))
      hxR ((tEnv_wf V) (B1.kept P) 0) (I1.match_t V P 0) hmemR hrspR hsvR (hcov hkR)
      (by rw [hpc1]; exact hp.label l20)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    have hx1 : pre ++ [ptrOf m0.dmem (reg m0 .rdi + 240#64) 1] = runFree m0.dmem (reg m0 .rdi) := by
      rw [← hpre, optVecFree, ite_eq_right_of_eq_false _ _ (eq_false hz)]
    obtain ⟨b, -, -, hb1, hbt⟩ := take_next hA (by rw [hx1])
    have hend : bl.take pre.length ++ [b] = bl := by
      rw [← hbt, hx1]
      exact take_all hA
    obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hkC, hrdiC⟩ := hcall
    refine free_done V P hdk hSf hfree hend B1 (rest := [(reg m0 .rdi, 256), (gotAddr "free", 8)])
      (sl_in hp (by omega) (by decide)) hxC ((tEnv_wf V) (B1.kept P) 0) (I1.match_t V P 0) hmemC hrspC hsvC
      (hcov hkC) hrdiC ?_ (by rw [hpc1])
    rw [hb1]
    exact I1.fload V P (o := 240) (f := 1) (by decide) 0

omit [Host] in
/-- The `Run`'s addresses, in the order the drop frees them. -/
theorem runFree_eq (d : DataMem) (a : BitVec 64) :
    runFree d a = [] ++ vecFree d (a + BitVec.ofNat 64 0) ++ vecFree d (a + BitVec.ofNat 64 24) ++
      rowSetFree d (a + 48#64) ++ optVecFree d (a + 240#64) := by
  rw [BitVec.add_zero, List.nil_append]
  rfl

include hp hdk hfree hSf V P hA in
/-- **After the prologue** (`5`): the `Vec`s at `0` and `24`, the `RowSet`, `prof`. -/
theorem rest_spec {Sc : Nat} (hrs : RowSetDropSpecH rt (Sc + 8)) (hSc : Sc + 8 ≤ S)
    (hpos : ∀ b ∈ bl, 0 < b.2) (hok : RowSetOk m0.dmem (reg m0 .rdi + 48#64))
    (hreads : ∀ r ∈ rowSetReads m0.dmem (reg m0 .rdi + 48#64), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)
    (st1 : MachineState) (I0 : Inv rt S σ bl m0 mp ([] : List (BitVec 64)).length st1)
    (hpc1 : st1.pc = if fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) 0 = 0 then
      Kraken.label! ProverX64V3Clmul.Execute.ExecuteRunRun.label_2 else Host.addrOf (k + 5)) :
    Eventually (step1 Host.exe) (Done rF rt S σ bl m0) st1 := by
  obtain ⟨hlen, -, l7, l12, -, -, hc5, ht7, hc10, -⟩ := runChk
  have hrun := runFree_eq m0.dmem (reg m0 .rdi)
  have hp1 : [] ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) <+: runFree m0.dmem (reg m0 .rdi) :=
    ⟨vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 24) ++ rowSetFree m0.dmem (reg m0 .rdi + 48#64) ++
      optVecFree m0.dmem (reg m0 .rdi + 240#64), by rw [hrun]; simp only [List.append_assoc]⟩
  have hp2 : [] ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) ++
      vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 24) <+: runFree m0.dmem (reg m0 .rdi) :=
    ⟨rowSetFree m0.dmem (reg m0 .rdi + 48#64) ++ optVecFree m0.dmem (reg m0 .rdi + 240#64),
      by rw [hrun]; simp only [List.append_assoc]⟩
  have hp3 : [] ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) ++
      vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 24) ++ rowSetFree m0.dmem (reg m0 .rdi + 48#64) <+:
      runFree m0.dmem (reg m0 .rdi) :=
    ⟨optVecFree m0.dmem (reg m0 .rdi + 240#64), by rw [hrun]⟩
  exact Eventually.bind (vec_tail hp hdk hfree hSf V P hA (o := 0) (ic := 5) (nx := 7) (by decide) (by omega)
    rfl l7 hc5 hp1 st1 I0 hpc1) fun st2 ⟨hpc2, I2⟩ ↦ Eventually.bind
      (vec_step hp hdk hfree hSf V P hA (o := 24) (it := 7) (nt := 3) (ic := 10) (nx := 12) (by decide)
        (by omega) rfl (by decide) rfl l12 ht7 hc10 hp2 st2 I2 hpc2) fun st3 ⟨hpc3, I3⟩ ↦ Eventually.bind
      (rowSet_step hp hdk V P hA hrs hSc hpos hok hreads hp3 st3 I3 hpc3) fun st4 ⟨hpc4, I4⟩ ↦
      end_step hp hdk hfree hSf V P hA hrun.symm st4 I4 hpc4

end

/-! ## The contract -/

section

/-- The drop's precondition from `RunDropSpec`'s, its stack `S - 16` for its calls. -/
theorem pre_of {S : Nat} (hS : 16 ≤ S)
    (h : GluePre rt S σ [(reg m0 .rdi, 256)] (runFree m0.dmem (reg m0 .rdi))
      (rowSetReads m0.dmem (reg m0 .rdi + 48#64)) bl m0) :
    Pre rF rt (S - 16) σ (tObj m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - 16 + rF.P + 8 = S := by show S - 16 + 8 + 8 = S; omega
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
/-- **`RunDropSpec`'s condition is satisfiable**: it holds of memory reading `0` everywhere (the `RowSet`
at `48` empty). -/
theorem runOk_empty (a : BitVec 64) : RowSetOk (∅ : DataMem) (a + 48#64) := RowSet.rowSetOk_empty _

/-- **`drop_glue::<Run>` meets `RunDropSpec`**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 16` bytes of stack and `drop_glue::<RowSet>`'s with the hole left alone (`RowSetDropSpecH`)
with `Sc + 8 ≤ S - 16`. -/
theorem runDrop_spec (hp : Placed rCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf + 16 ≤ S)
    {Sc : Nat} (hrs : RowSetDropSpecH rt (Sc + 8)) (hSc : Sc + 24 ≤ S) : RunDropSpec rt S := by
  intro σ bl m0 ⟨hok, hpre⟩
  have V := pre_of (by omega) hpre
  have hA : bl.map (·.1) = runFree m0.dmem (reg m0 .rdi) := hpre.2.2.2.2.1
  have hpos : ∀ b ∈ bl, 0 < b.2 := fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2
  have hreads := hpre.2.2.2.2.2.2.2.2
  have hSf' : Sf ≤ S - 16 := by omega
  have eSS : S - 16 + rF.P + 8 = S := by show S - 16 + 8 + 8 = S; omega
  obtain ⟨hlen, l0, -, -, -, hent, -⟩ := runChk
  rw [hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done rF rt (S - 16) σ bl m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost⟩
  -- The prologue (`0` to `4`): the push, the `Run` in RBX, the first `Vec`'s test.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrbx1, hk1⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm rF m0, (reg m0 .rdi, 256)] (fun _ ↦ 0) 0
  have hW0 := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) tObj_mem (tWithin (o := 0) (n := 8) V (by decide) (by decide))
    (by decide)
  have hT : Within (reg m0 .rdi) 256 (reg m0 .rdi) 256 := ⟨Nat.le_refl _, Nat.le_refl _⟩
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
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 256)]) (rF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e0 : env0.load 1 0 8 = BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) 0) := by
    show _ = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * 0)) 8)
    rw [add_add_ofNat]
    exact LibcWitness.load_of_wordAt ⟨hW0.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (cz 0) ProverX64V3Clmul.Execute.ExecuteRunRun.label_2) (Host.addrOf (k + 0 + (sl 0 5).length)) st)
    (sl_in hp (by omega) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv rt (S - 16) σ bl m0 st1.data ([] : List (BitVec 64)).length st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩,
      by rw [hm1.regs .rbx _ hrbx1]; exact BitVec.add_zero _, fun r hr ↦ by rw [hm1.regs r _ (hk1 r hr)]; rfl⟩
  simp only [PcOk] at hpc1
  rw [cz_eval e0 (wordOf_lt8 _ _), sl_len (by omega)] at hpc1
  refine rest_spec hp hdk hfree hSf' V P hA hrs (by omega) hpos hok hreads st1 I0 ?_
  rw [hpc1]
  simp only [decide_eq_true_eq, Nat.add_zero]

/-- **`drop_glue::<Run>` meets `RunDropSpec`**, placed at `k`, with `drop_glue::<RowSet>` placed at
`kr` (its contract with the hole left alone, `rowSetDropH_spec`, on `S - 16` bytes of stack), using
`free`'s contract with `Sf ≤ S - 64` bytes of stack. -/
theorem runDrop_placed (hp : Placed rCode k) {kr : Nat}
    (hrs : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 64 ≤ S) : RunDropSpec rt S :=
  runDrop_spec hp hdk hfree (by omega) (Sc := S - 24)
    (ProverX64V3Clmul.DropGlue.RowSet.rowSetDropH_spec hrs hdk hfree (by omega)) (by omega)

end

end

#guard_axioms runDrop_spec
#guard_axioms runDrop_placed

end ProverX64V3Clmul.DropGlue.Run
