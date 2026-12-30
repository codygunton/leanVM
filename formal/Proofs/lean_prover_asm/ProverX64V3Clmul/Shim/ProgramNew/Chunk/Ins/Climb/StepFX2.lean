module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepFX

/-!
# A level of the climb: a full parent's split, to the half's insert

`fl_fx`: from `FL pi` to `FX pi`, the split in memory; the insert into the half (`QI`) starts.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
theorem fx_len (pi : Nat) : (FX pi).rs.length = 14 := rfl

/-- **The split in memory, the half's insert starts** (`FL` to `FX`). -/
theorem fl_fx (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w pi h H : Nat} (hpi : pi < 12) (hok : okF pi = true)
    {c91 c92 c95 c96 : BitVec 64} (h96 : c96 ≠ 0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (FL pi) (QF rt r cj w c91 c92 c95 c96 (fP3 (smid pi)) (fN3 (smid pi))
      (some (smid pi)) (EH h H)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ c97 c98 c99 c100, MidV cj w c97 c99 ∧
      r.In S (FX pi) (QI rt r cj w (exF c91 c92 c97 c98) 1 (fun a ↦ a = c95 ∨ a = c96) (xbOf pi)
        (sxlen pi) (sidx pi) idF (EF c91 c92 c95 c96 c97 c98 c99 c100 h H)) st') st := by
  simp only [okF, Bool.and_eq_true] at hok
  obtain ⟨l, hw, hP⟩ := m1_spec hok.1.1.1.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, h12⟩, hok2⟩, hcovH⟩, hkids⟩, hon11⟩, hon13⟩, hon12⟩ := hP
  have hm6 := smid_range pi
  set m := smid pi with hmdef
  set cnt := 11 - m with hcnt
  refine walk_one hr.1 hA hw (.inl rfl) (by rw [hstop]; trivial) fun st' ⟨hm0, _, hpc⟩ => ?_
  rw [hstop] at hpc
  let env := (FL pi).envAt r.k g st.data
  obtain ⟨ns, nR, nT, v, d0, P, hcx, e91, e92, e95, e96, hP', hPa, hPL, hPh, hRh, hag, hmP, hmN,
    hMid, hEH⟩ := hA.p
  obtain ⟨hh90, hH70, hPhh⟩ := hEH
  rw [gLow_lt (by decide)] at hh90 hH70
  obtain ⟨e, hPe, h97, h98, h99, h100⟩ := hMid m rfl
  have hl := hcx.links
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σr, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  have hok3 := okS_all m (by omega) (by omega)
  have hatP := hcx.at0 P hP'
  have hel : P.edges.length = 12 := by rw [(hatP.2.2.2.2.2.2 hPh).1, hPL]
  have hPs : P.size = 464 := size_int hPh
  have hNn := base_ne_nodes hcx.base.1 (c := c96) (n := 464)
    (List.mem_append_right _ (by simp only [newBlk, h96, ↓reduceIte, List.mem_singleton])) (by omega)
  -- the register: the half
  have h12' : st'.data.regs.get64 .r12 = (Sym.ptr (sxr pi) 0).eval env := by
    rcases h12 with h | ⟨hs, h⟩
    · exact hm0.regs .r12 _ h
    · rw [hm0.regs .r12 _ h, sideIte_eval]
      simp only [sxr, hs, ↓reduceIte]
      rfl
  have hm := hm0.withReg h12'
  -- the regions
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
      (flatBlocks ns ++ (vecBlock 2 c91.toNat c92.toNat ++ newBlk c96 464)) with hnb
  have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
  have hnode : ∀ y ∈ ns, (y.a, y.size) ∈ nb := fun y hy => hflat _ (node_mem_flat hy)
  have hxN : ((c96, 464) : HeapBlock) ∈ nb := List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (by
      simp only [newBlk, h96, ↓reduceIte, List.mem_singleton]))))
  have hlive : ∀ y ∈ nb, y ∈ σr.live := fun y hy => (how y hy).2.1
  have hnwb : ∀ y ∈ nb, NoWrap y.1 y.2 := fun y hy => (hrtσ.2.1.1.2.2 y (hlive y hy)).2.1
  have hap : ∀ y ∈ nb, ∀ z ∈ nb, y ≠ z → Apart y.1 y.2 z.1 z.2 := fun y hy z hz hne =>
    ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (hlive y hy) (hlive z hz) hne
  have hreg11 : env.regions[11]? = some (P.a, 464) := by rw [hPa]; rfl
  have hreg13 : env.regions[13]? = some (c96, 464) := by rw [← e96]; rfl
  -- the children: regions `14` on, `P`'s children past the middle
  have hchild : ∀ j (hj : j < cnt), g (101 + j) = P.edges[m + 1 + j]'(by omega) := by
    intro j hj
    have hal := hA.m.aliases _ (14 + j) 0 (by
      show ((FL pi).aliases).lookup _ = _
      exact lookup_chAl 13 14 0 cnt j hj)
    have hbj : env.regions[14 + j]? = some (g (101 + j), 368) := by
      show ((FL pi).regions g)[14 + j]? = _
      rw [Cut.regions_get, fl_rs, ← List.append_assoc,
        List.getElem?_append_right (by simp [baseRs, nR3, pR]),
        show 14 + j - (baseRs ++ nR3).length = j by simp [baseRs, nR3, pR], chRs_get hj]
      rfl
    rw [Env.base_eq hbj, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    rw [← hal]
    have hu := usize_xmap hmN (o1 := 368 + 8 * (m + 1 + j)) (o2 := 368 + 8 * (0 + j)) (by omega)
      (fun t ht => (okS_spec hok3 (t := 368 + 8 * (0 + j) + t) (by omega)).1
          (.old (368 + 8 * (m + 1 + j) + t)) (by
            rw [splitRF_edge (by omega) (by omega),
              show 368 + 8 * (0 + j) + t + 8 * (m + 1) = 368 + 8 * (m + 1 + j) + t by omega]))
      ((hatP.2.2.2.2.2.2 hPh).2 (m + 1 + j) (by omega))
    show env.load 13 (368 + 8 * (0 + j)) 8 = _
    simp only [off] at hu
    rw [load_usize hreg13 hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hkid : ∀ j (hj : j < cnt), ∃ c ∈ ns, c.a = g (101 + j) ∧ c.p = P.a ∧ c.pi = m + 1 + j ∧
      c.h + 1 = P.h := fun j hj => by
    obtain ⟨c, hc, hca, hcp, hcpi, hch⟩ := hl.down P hP' (m + 1 + j) (by omega)
    exact ⟨c, hc, by rw [hca, hchild j hj], hcp, hcpi, hch⟩
  choose c hc hca hcp hcpi hch using hkid
  have hregc : ∀ j (hj : j < cnt), env.regions[14 + j]? = some ((c j hj).a, 368) := by
    intro j hj
    show ((FL pi).regions g)[14 + j]? = _
    rw [Cut.regions_get, fl_rs, ← List.append_assoc,
      List.getElem?_append_right (by simp [baseRs, nR3, pR]),
      show 14 + j - (baseRs ++ nR3).length = j by simp [baseRs, nR3, pR], chRs_get hj, hca]
    rfl
  -- a moved child of `P` is one of them
  have hmoved : ∀ y ∈ ns, y.p = P.a → m + 1 ≤ y.pi → ∃ j, ∃ hj : j < cnt, y = c j hj := by
    intro y hy hyp hypi
    obtain ⟨q, hq, hqa, -, hqe⟩ := hl.up y hy (by rw [hyp]; exact hl.ne0 P hP')
    rw [hl.eq_of_a hq hP' (hqa.trans hyp)] at hqe
    obtain ⟨hlt, hye⟩ := List.getElem?_eq_some_iff.mp hqe
    have hj : y.pi - (m + 1) < cnt := by omega
    refine ⟨_, hj, hl.eq_of_a hy (hc _ hj) ?_⟩
    have h2 : P.edges[m + 1 + (y.pi - (m + 1))]? = some y.a := by
      rw [show m + 1 + (y.pi - (m + 1)) = y.pi by omega]; exact hqe
    rw [List.getElem?_eq_getElem (by omega)] at h2
    rw [hca, hchild _ hj]; exact (Option.some.inj h2).symm
  have hcP : ∀ j (hj : j < cnt), (c j hj).a ≠ P.a := fun j hj he => by
    have := hch j hj
    rw [hl.eq_of_a (hc j hj) hP' he] at this
    omega
  have hcinj : ∀ j1 (h1 : j1 < cnt) j2 (h2 : j2 < cnt), (c j1 h1).a = (c j2 h2).a → j1 = j2 :=
    fun j1 h1 j2 h2 he => by
      have := congrArg FNode.pi (hl.eq_of_a (hc j1 h1) (hc j2 h2) he)
      rw [hcpi, hcpi] at this
      omega
  -- the leaf's writes: the frame and the children
  set lim : List (Nat × Nat × Nat) := [(0, 0, fsz)] ++ kidsLim 14 cnt with hlimdef
  have hww : writesWithin l.S lim = true := by have := writesWithin_of_edgeOk2 hok2; exact this
  have hs1 : SameOutside st.data.dmem st'.data.dmem (InLim env lim) :=
    hm.sameOutside_within hA.wf hww
  have hc0 : (FL pi).rs[0]? = some (17, fsz + 8) := rfl
  have hcls : ∀ a, InLim env lim a → InLim env [(0, 0, fsz)] a ∨
      ∃ j, ∃ hj : j < cnt, InRange (c j hj).a 368 a := by
    rintro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [hlimdef, kidsLim, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
      at hq
    rcases hq with rfl | ⟨j, hj, rfl⟩
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩
    · rw [hregc j hj, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      have hnw := hnwb _ (hnode _ (hc j hj))
      have hsz := (c j hj).size_ge
      unfold NoWrap at hnw
      simp only at hnw h1 h2
      exact .inr ⟨j, hj, (inRange_iff (n := 368) (by omega)).mpr ⟨by omega, by omega⟩⟩
  have hscr : ∀ a, InLim env [(0, 0, fsz)] a → scratchRet r.m0 S a :=
    fun a h => Coll.lim0_scratch hr.2 hS hA hc0 h
  have hRW : ∀ a, InLim env lim a → scratchRet r.m0 S a ∨ InRegions nb a := by
    intro a h
    rcases hcls a h with h | ⟨j, hj, h⟩
    · exact .inl (hscr a h)
    · exact .inr ⟨_, hnode _ (hc j hj), inRange_le h (c j hj).size_ge⟩
  -- a node's byte: kept, or a moved child's in its region
  have hbyte : ∀ y ∈ nb, ∀ t < y.2, (∀ j (hj : j < cnt), y ≠ ((c j hj).a, (c j hj).size)) →
      st'.data.dmem.get? (y.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (y.1 + BitVec.ofNat 64 t) := by
    intro y hy t ht hyc
    refine hs1 _ fun hin => ?_
    rcases hcls _ hin with h | ⟨j, hj, h⟩
    · exact live_off_stack hr.2 hnf (hlive y hy) ht (hscr _ h)
    · exact not_inRange_of_apart (hnwb y hy) (hnwb _ (hnode _ (hc j hj)))
        (hap y hy _ (hnode _ (hc j hj)) (hyc j hj)) ht (inRange_le h (c j hj).size_ge)
  have hnotc : ∀ y ∈ ns, (∀ j (hj : j < cnt), y.a ≠ (c j hj).a) →
      ∀ j (hj : j < cnt), (y.a, y.size) ≠ ((c j hj).a, (c j hj).size) :=
    fun y _ h j hj he => h j hj (congrArg Prod.fst he)
  -- `P`'s and `N`'s bytes: the leaf kept them
  have hPkeep : ∀ t < 464, st'.data.dmem.get? (P.a + BitVec.ofNat 64 t) =
      st.data.dmem.get? (P.a + BitVec.ofNat 64 t) := fun t ht =>
    hbyte _ (hnode P hP') t (by simp only; omega) (hnotc P hP' fun j hj h => hcP j hj h.symm)
  have hNkeep : ∀ t < 464, st'.data.dmem.get? (c96 + BitVec.ofNat 64 t) =
      st.data.dmem.get? (c96 + BitVec.ofNat 64 t) := fun t ht =>
    hbyte _ hxN t ht fun j hj he => hNn _ (hc j hj) (congrArg Prod.fst he).symm
  have hmP' := hmP.keep hPkeep
  have hmN' := hmN.keep hNkeep
  -- the split's nodes in memory
  have hm11 : m < P.vals.length := by omega
  set ns' := splitCfg ns P m c96 with hns'
  have hLd : (splitL P m).At st'.data.dmem := by
    refine hatP.splitL hm11 (fun t ht h => ?_) ?_
    · have := (okS_spec hok3 (t := t) (by omega)).2.2.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(362 ≤ t ∧ t < 364) by omega))] at this
      exact hmP' t (by omega) _ this
    · exact hmP'.word_lt (o := 362) (by omega) (by omega) fun t ht => by
        have := (okS_spec hok3 (t := 362 + t) (by omega)).2.2.2
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 362 ≤ 362 + t ∧ 362 + t < 364 by omega))] at this
        rw [this, Nat.add_sub_cancel_left]
  have hNd : (splitR P m c96).At st'.data.dmem := by
    refine hatP.splitR hPh hPL (by omega) (XMap.sub hmN' fun t ht s hs =>
      (okS_spec hok3 ht).1 s hs) ?_ ?_
    · have := hmN'.usize_lt (o := 0) (c := 0) (by omega) (by decide) fun t ht => by
        rw [Nat.zero_add]; exact (okS_spec hok3 (t := t) (by omega)).2.1 ht
      simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
    · exact hmN'.word_lt (o := 362) (by omega) (by omega) fun t ht => by
        rw [(okS_spec hok3 (t := 362 + t) (by omega)).2.2.1 ⟨by omega, by omega⟩,
          Nat.add_sub_cancel_left]
  -- a moved child's bytes past its region: kept
  have hkidhi : ∀ j (hj : j < cnt), ∀ t, 368 ≤ t → t < (c j hj).size →
      st'.data.dmem.get? ((c j hj).a + BitVec.ofNat 64 t) =
        st.data.dmem.get? ((c j hj).a + BitVec.ofNat 64 t) := by
    intro j hj t h1 h2
    have hy := hnode _ (hc j hj)
    refine hs1 _ fun hin => ?_
    rcases hcls _ hin with h | ⟨j', hj', h⟩
    · exact live_off_stack hr.2 hnf (hlive _ hy) h2 (hscr _ h)
    · by_cases hjj : j' = j
      · subst hjj
        unfold InRange at h
        have hnw := hnwb _ hy
        unfold NoWrap at hnw
        simp only at hnw
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · exact not_inRange_of_apart (hnwb _ hy) (hnwb _ (hnode _ (hc j' hj')))
          (hap _ hy _ (hnode _ (hc j' hj')) fun he => hjj (hcinj _ _ _ _ (congrArg Prod.fst he).symm))
          h2 (inRange_le h (c j' hj').size_ge)
  have hchAt : ∀ y ∈ ns, y.a ≠ P.a → y.p = P.a → m + 1 ≤ y.pi →
      ({ y with p := c96, pi := y.pi - (m + 1) } : FNode).At st'.data.dmem := by
    intro y hy hyP hyp hypi
    obtain ⟨j, hj, rfl⟩ := hmoved y hy hyp hypi
    have hk := kidsAt_spec hkids j hj
    have hpi' : (c j hj).pi - (m + 1) = 0 + j := by rw [hcpi]; omega
    rw [hpi']
    refine FNode.At.reparent (hcx.at0 _ (hc j hj)) (fun t ht => ?_) ?_ ?_
    · by_cases ht3 : t < 368
      · rcases byte_only hm (hregc j hj) hk.2.2 (t := t) ht3 with ⟨x, hx, h1, h2⟩ | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .inl (.inl h2)
          · exact .inl (.inr ⟨h1, h2⟩)
        · exact .inr (h.trans (hag _ (hc j hj) (hcP j hj) _ (List.mem_singleton_self _) t ht))
      · exact .inr ((hkidhi j hj t (by omega) ht).trans
          (hag _ (hc j hj) (hcP j hj) _ (List.mem_singleton_self _) t ht))
    · have := usize_wrote hm (hregc j hj) (o := 0) (by omega) hk.1
      rw [ptr_eval hreg13] at this
      simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
    · exact word2_wrote hm (hregc j hj) (by omega) (by omega) hk.2.1
  have hother : ∀ y ∈ ns, y.a ≠ P.a → ¬(y.p = P.a ∧ m + 1 ≤ y.pi) →
      AgreeBlks [(y.a, y.size)] d0 st'.data.dmem := by
    intro y hy hyP hyc b hb t ht
    rw [List.mem_singleton] at hb
    subst hb
    rw [hbyte _ (hnode y hy) t ht (hnotc y hy fun j hj he => hyc (by
      rw [hl.eq_of_a hy (hc j hj) he]; exact ⟨hcp j hj, by rw [hcpi]; omega⟩))]
    exact hag y hy hyP _ (List.mem_singleton_self _) t ht
  have hatS : ∀ y ∈ ns', y.At st'.data.dmem :=
    splitCfg_at hl hP' hcx.at0 hother hLd hNd hchAt
  -- the function's blocks
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' := Coll.RtIn.write hr.2 hrt hs1 hk hm.df hRW
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
      st'.data.dmem := by
    intro b hb' t ht
    exact hbyte b (List.mem_append_left _ hb') t ht fun j hj he =>
      (List.nodup_append.mp hnd).2.2 b hb' _ (List.mem_append_left _ (node_mem_flat (hc j hj))) he
  have hbk := blkG_of hb hagB hrt'
  have hnew : newBlk c96 464 = [(c96, 464)] := by simp only [newBlk, h96, ↓reduceIte]
  rw [hnew] at hbk
  have hPm : P.vals[m] = e := by
    have := List.getElem?_eq_getElem hm11
    rw [hPe] at this
    exact (Option.some.inj this).symm
  have hbk' := Chunk.BlkG.perm hbk (perm_split hl hP' hPh hm11 (vecBlock 2 c91.toNat c92.toNat))
  rw [hPm] at hbk'
  obtain ⟨-, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩ := hcx.base
  have hex : exF c91 c92 (g 97) (g 98) = vecBlock 2 c91.toNat c92.toNat ++ vecBlock 2 e.2.1 e.2.2.1 := by
    rw [exF, h97, h98]
  -- the middle entry's bounds
  have hve := hatP.2.2.2.2.1 m hm11
  rw [hPm] at hve
  have hvo' := hvo P hP' e (List.mem_of_getElem? hPe)
  refine .done _ ⟨g 97, g 98, g 99, g 100, ⟨by rw [h99, h97]; exact hve.2.2.2.2.1,
    by rw [h97]; exact hve.2.2.2.2.2, by rw [h99]; exact hvo'.1, by rw [h97]; exact hvo'.2⟩, ?_⟩
  -- the nodes' context at `FX`
  have hTP : nT.a ≠ P.a := fun he => by
    have := hcx.hTh
    rw [hl.eq_of_a hcx.hT hP' he] at this; omega
  have hRP : nR.a ≠ P.a := fun he => by
    rw [hl.eq_of_a hcx.hR hP' he] at hRh; omega
  have hRs : splitUpd P m c96 nR = nR := by
    rw [splitUpd_other hRP]
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hl.ne0 P hP' (h.1.symm.trans hcx.hRp))
  have hRmem : nR ∈ ns' := hRs ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem hcx.hR)
  have hTk := splitUpd_keep (P := P) (m := m) (N := c96) hTP
  have hctx : Ctx rt r cj w (exF c91 c92 (g 97) (g 98)) 1 (fun a ↦ a = c95 ∨ a = c96) ns' nR
      (splitUpd P m c96 nT) v st'.data.dmem g st'.data :=
    { base := ⟨by rw [hex]; exact hbk', hcj, h67, h72, hlo, hhi, h74, h71,
        vecsOk_splitCfg hl hP' hvo⟩
      links := splitCfg_links hl hP' hPh (by rw [hel, hPL]) hm11 hNn h96
      ent := by
        have h1 := entries_splitCfg (N := c96) hl hP' hm11
        rw [← hns'] at h1
        have h2 := hcx.ent
        omega
      at0 := hatS
      hT := List.mem_cons_of_mem _ (List.mem_map_of_mem hcx.hT)
      hTa := by rw [splitUpd_a]; exact hcx.hTa
      hTv := by rw [hTk.2.2]; exact hcx.hTv
      hTh := by rw [hTk.1]; exact hcx.hTh
      hR := hRmem
      hRa := hcx.hRa
      hRp := hcx.hRp
      hR69 := hcx.hR69
      mid := hcx.mid }
  have hLmem : splitL P m ∈ ns' := splitUpd_P ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem hP')
  have hNmem : splitR P m c96 ∈ ns' := List.mem_cons_self
  have hroot := hl.hroot
  obtain ⟨rt0, hrt0m, hrt0a, -, -⟩ := hroot
  have hEF : ∀ X : FNode, X.h = P.h → (X.a = g 89 ∨ X.a = g 96) →
      EF c91 c92 c95 c96 (g 97) (g 98) (g 99) (g 100) h H ns' X (gQ g) := fun X hXh hXa => by
    simp only [EF, gQ_lt (show 95 < 101 by decide), gQ_lt (show 96 < 101 by decide),
      gQ_lt (show 97 < 101 by decide), gQ_lt (show 98 < 101 by decide),
      gQ_lt (show 99 < 101 by decide), gQ_lt (show 100 < 101 by decide),
      gQ_lt (show 89 < 101 by decide), gQ_lt (show 69 < 101 by decide),
      gQ_lt (show 90 < 101 by decide), gQ_lt (show 70 < 101 by decide),
      gQ_lt (show 91 < 101 by decide), gQ_lt (show 92 < 101 by decide)]
    refine ⟨e95, e96, trivial, trivial, trivial, trivial, ⟨splitL P m, hLmem, hPa, hXh.symm⟩,
      ⟨splitR P m c96, hNmem, e96.symm, rfl, hXh.symm⟩, hXa, ?_, ?_, hh90, hH70, by omega, e91,
      e92⟩
    · rw [e96]; exact fun he => hNn rt0 hrt0m (hrt0a.trans he.symm)
    · rw [e96, ← hPa]; exact hNn P hP'
  have hsl := sidx_le pi hpi
  have hgen : ∀ j < 101, gOf [] env j = g j := fun j _ => Coll.gOf_none rfl
  refine ⟨_, hA.next (B := FX pi) hm hpc hok2 (fresh2_none (by rw [fx_len])) (fun q hq => by cases hq)
    (fun q hq => by cases hq) ?_ (QI.ghosts (by unfold xbOf; split <;> decide) (g := g) hgen ?_)⟩
  · -- the leaf's writes: the frame, the children (the heap)
    intro a h
    simp only [covH, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcovH
    rcases h with h | h
    · obtain ⟨q, hqm, hrest⟩ := h
      rcases hcovH q hqm with hcq | hq11
      · exact .inl (covered_spec (g' := gOf [] env) (fun _ _ => rfl) hcq
          ⟨q, List.mem_singleton_self _, hrest⟩)
      · rcases List.mem_append.mp hqm with hqd | hql
        · simp only [FL, mk, dirty0, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hqd
          rcases hqd with rfl | rfl <;> simp at hq11
        · rcases hcls a ⟨q, hql, hrest⟩ with hf | ⟨j, hj, hin⟩
          · exact .inl (covered_spec (g' := gOf [] env) (fun _ _ => rfl)
              (by simpa using hcovH (0, 0, fsz) (List.mem_append_right _ List.mem_cons_self)) hf)
          · have hy := hnode _ (hc j hj)
            obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (hnwb _ hy) (inRange_le hin (c j hj).size_ge)
            exact .inr ((how _ hy).2.2 t ht)
    · exact .inr h
  · -- the half
    by_cases hs : sgt pi = true
    · have hXL : (splitR P m c96).vals.length = sxlen pi := by
        simp only [splitR, List.length_drop, sxlen, hs, ↓reduceIte]; omega
      refine ⟨ns', nR, splitUpd P m c96 nT, v, st'.data.dmem, splitR P m c96, hctx, hNmem,
        by simp only [xbOf, hs, ↓reduceIte]; exact e96.symm, hXL, hsl.1, hsl.2, hPh, hRh,
        fun _ _ _ _ _ _ _ => rfl, XMap.refl g _,
        hEF _ rfl (.inr e96.symm)⟩
    · have hXL : (splitL P m).vals.length = sxlen pi := by
        simp only [splitL, List.length_take, sxlen, hs, ↓reduceIte, Bool.false_eq_true]; omega
      refine ⟨ns', nR, splitUpd P m c96 nT, v, st'.data.dmem, splitL P m, hctx, hLmem,
        by simp only [xbOf, hs, ↓reduceIte, Bool.false_eq_true]; exact hPa, hXL,
        hsl.1, hsl.2, hPh, hRh, fun _ _ _ _ _ _ _ => rfl, XMap.refl g _, hEF _ rfl (.inl hPa)⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
