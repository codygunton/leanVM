module

public import ProverAsm.Layout.X64.Build.Front
public import ProverAsm.Contract.Prove.ColdPast
public import ProverAsm.Contract.Prove.ColdMovedStart
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Layout.TableFill.Win
import ProverAsm.Contract.Prove.BuildStart
import ProverAsm.Heavy

/-!
# The cuts' regions across the pool's setup

The regions of the build's cuts (`keptRegions`) at the call that sets `POOL` up:

- `kept_gone`: none is in a block that may be gone by then;
- `kept_same`: the setup and its call change none of their bytes but `POOL`'s own and the 8 bytes below the frame
(return addresses);
- `pool_sep`: only the region of `POOL` has bytes of it;
- `kept_some`: all are data memory after it;
- `pb_moved`: the facts on the start's ghosts (`PB`) are the same at the moved start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

private theorem kept_objs : ∀ o ∈ Obj.static (poolLabel, 16) :: spawnObjs, o ≠ .cell (inTaskDtpoffLabel, 1) ∧
    o ≠ .static (topologyLabel, 24) ∧
    o ≠ .static (globalPanicCountLabel, 8) := by decide +kernel

private theorem writes_sub : Obj.static (poolLabel, 16) :: spawnObjs ⊆ setupObjs := by decide +kernel

variable [Host] {rt : Runtime} {S Si : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {off n k : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 p wp : BitVec 64}
      {line0 line : BitVec 64 × Nat} {gone : List (BitVec 64 × Nat)}
  {m0 m e d : MachineData} {d' : DataMem} {q : BitVec 64}

/-- **No byte of the cuts' regions is in a block that may be gone** at the setup. -/
theorem kept_gone (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line0) m0)
    (hG : GoneOk S σ0 a m0 line0 gone) (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) :
    ¬ InRegions gone q := by
  rintro ⟨b, hb, hx⟩
  have hbl : b ∈ σ0.live := hG.live b hb (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)
  have hall : ∀ {o' : Obj}, o' ∈ setupObjs → o'.In proveImageAll := fun h ↦ setupObj_in setup_sub_proveAll h
  have caller : InRegions (frameRegion S m0 :: callerRegions a m0) q → False := hG.caller q ⟨b, hb, hx⟩
  have image : ∀ {r}, r ∈ imageList tb → InRange r.1 r.2 q → False := fun hr h ↦ ((F.image _ hr).2 q h).2 b hbl hx
  rcases kept_cases hq with h | ⟨r, hr, h⟩ | ⟨l, hl, h⟩ | (h | h | h) | ⟨r, hr, h⟩
  · exact caller ⟨_, List.mem_cons_self, F.frame_of (.inr h)⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact caller ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr)), h⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact image (Obj.region (tb := tb) (hall inTask_obj)) h
  · obtain ⟨i, hi, rfl⟩ := inRange_eq h
    exact F.runtime.2.2.2.2.1.2.1 b hbl l hl i hi hx
  · exact image (Obj.region (tb := tb) (hall (o' := .static (topologyLabel, 24)) (by decide +kernel)))
      (Nat.lt_of_lt_of_le h (show topoBytes ≤ 24 by decide))
  · exact image (Obj.region (tb := tb) (hall (o' := .static (poolLabel, 16)) (by decide +kernel)))
      (Nat.lt_of_lt_of_le h (show 12 ≤ 16 by decide))
  · exact image (Obj.region (tb := tb) (hall (o' := .static (globalPanicCountLabel, 8)) (by decide +kernel))) h
  · refine image (r := r) (fixed_region ?_) h
    rcases List.mem_append.mp hr with hr | hr
    · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_left _ hr))).1
    · rcases List.mem_append.mp hr with hr | hr
      · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_left _ hr))).1
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
        · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_right _ hr))).1

/-- `POOL`'s static and what the setup's thread start writes share no byte with a region of the cuts but `POOL`'s. -/
private theorem kept_sep (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line0)
    m0) (hG : GoneOk S σ0 a m0 line0 gone)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    {o : Obj} (ho : o ∈ Obj.static (poolLabel, 16) :: spawnObjs) {x : BitVec 64 × Nat}
    (hx : x ∈ keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (hne : x ≠ (addrOf poolLabel, 12))
    (hq : InRange x.1 x.2 q) : ¬ InRange (o.at tb).1 (o.at tb).2 q := by
  intro hoq
  have hin : o.In proveImage := setupObj_in setup_sub_prove (writes_sub ho)
  have hall : ∀ {o' : Obj}, o' ∈ setupObjs → o'.In proveImageAll := fun h ↦ setupObj_in setup_sub_proveAll h
  have firm : InRegions (frameRegion S m0 :: callerRegions a m0) q → False := fun hf ↦
      (F.firm hG hreads hf).image ⟨_, Obj.region hin, hoq⟩
  have read : ∀ r ∈ buildReads proveBuildLoc m0, InRange r.1 r.2 q → False := fun r hr h ↦
    firm ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr)), h⟩
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q → False := fun l hl h ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_eq h
    exact F.link.got (Obj.region (hall (writes_sub ho))) l hl i hi hoq
  have ro : InRegions (ProverAsm.Statement.vtableRegions buildVtables ++ buildRod) q → False := fun h ↦ by
    obtain ⟨r, hr, h⟩ := mem_back h
    refine obj_fixed F.link (hall (writes_sub ho)) (r := r) ?_ h hoq
    rcases List.mem_append.mp hr with hr | hr
    · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_left _ hr))).1
    · rcases List.mem_append.mp hr with hr | hr
      · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_left _ hr))).1
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
        · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_right _ hr))).1
  rcases List.mem_append.1 hx with hr | hr
  swap
  · exact ro (lcpi_back hr hq)
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨y, hy, rfl⟩) | rfl)
  · exact firm ⟨_, List.mem_cons_self, F.frame_of (.inr hq)⟩
  · exact read _ (by simp [buildReads]) hq
  · exact read _ (by simp [buildReads]) hq
  · exact got "malloc" (by simp [runtimeSyms]) hq
  · exact obj_disjoint F.link (hall (writes_sub ho)) (hall inTask_obj) (kept_objs o ho).1 hoq hq
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hq
  · rcases List.mem_cons.1 (show y ∈ (topologyLabel, 80, 20) :: (poolLabel, 81, 12) :: (globalPanicCountLabel, 82, 8) ::
        labR.drop 3 from hy) with rfl | hy
    · exact obj_disjoint F.link (hall (writes_sub ho)) (hall (o' := .static (topologyLabel, 24)) (by decide +kernel))
        (kept_objs o ho).2.1 hoq (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hne rfl
    rcases List.mem_cons.1 hy with rfl | hy
    · exact obj_disjoint F.link (hall (writes_sub ho))
        (hall (o' := .static (globalPanicCountLabel, 8)) (by decide +kernel)) (kept_objs o ho).2.2 hoq hq
    · exact ro (lab_fixed hy hq)
  · exact read _ (by simp [buildReads]) hq

/-- **The setup writes no byte of the cuts' regions** but `POOL`'s. -/
theorem kept_unwritten (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line0)
    m0) (hG : GoneOk S σ0 a m0 line0 gone)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q)
    (hp : ¬ InRange (addrOf poolLabel) 12 q) :
    ∀ o ∈ Obj.static (poolLabel, 16) :: spawnObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q := by
  intro o ho
  obtain ⟨x, hx, hin⟩ := hq
  exact kept_sep F hG hreads ho hx (fun h ↦ hp (by rw [h] at hin; exact hin)) hin

/-- **A region of the cuts of another size than `POOL`'s 12 bytes** has none of these bytes. -/
theorem pool_sep (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line0)
    m0) (hG : GoneOk S σ0 a m0 line0 gone)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    {x : BitVec 64 × Nat} (hx : x ∈ keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (h12 : x.2 ≠ 12)
    (hq : InRange x.1 x.2 q) : ¬ InRange (addrOf poolLabel) 12 q := fun h ↦
  kept_sep F hG hreads List.mem_cons_self hx (fun e ↦ h12 (by rw [e])) hq
    (Nat.lt_of_lt_of_le h (show 12 ≤ 16 by decide))

section
variable (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line0) m0)
  (hG : GoneOk S σ0 a m0 line0 gone) (B : BeforeSetup rt S σ0 tb off gone line m0 σ m) (su : SetUp proveImage rt Si σ σ'
      tb off line n p wp m e)
include F hG B su

/-- **After the setup all bytes of the cuts' regions are data memory.** -/
theorem kept_some (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) : (e.dmem.get? q).isSome := by
  obtain ⟨ho, hm, -⟩ := keep_off F.buildPre F.eight hq
  have hg := kept_gone F hG hq
  exact su.kept.kept q (B.kept q ho hg hm) fun hx ↦ not_loose hm ho hg (B.own q hx)

/-- **The setup and its call keep the bytes of the cuts' regions** but `POOL`'s and the 8 bytes below the frame: `d` the
state at the test. -/
theorem kept_same (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hr : rspOf m = rspOf m0 - 8#64)
    (hS : Si + 8 ≤ S)
    (h16 : 16 ≤ S) (hs : SameOutside d.dmem m.dmem (InRange (rspOf m0 - 16#64) 16))
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) (hp : ¬ InRange (addrOf poolLabel) 12 q)
    (h8 : ¬ InRange (rspOf m0 - 8#64) 8 q) : e.dmem.get? q = d.dmem.get? q := by
  obtain ⟨ho, hm, hst⟩ := keep_off F.buildPre F.eight hq
  have hg := kept_gone F hG hq
  have h1 := F.runtime.1.1
  have hF := (rspOf m0).isLt
  have hql := q.isLt
  have e8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (x := rspOf m0) (n := 8) (by omega)
  have e16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := Fragment.sub_toNat (x := rspOf m0) (n := 16) (by omega)
  have eS : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := Fragment.sub_toNat h1
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e8]; omega), e8] at h8
  rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS] at hst
  refine (su.kept.same q (B.kept q ho hg hm) (fun hx ↦ not_loose hm ho hg (B.own q hx)) (fun hx ↦ ?_)
      (kept_unwritten F hG hreads hq hp)).trans
    (hs q fun hx ↦ ?_)
  · unfold scratchRet at hx
    have eI : (rspOf m0 - 8#64 - BitVec.ofNat 64 Si).toNat = (rspOf m0).toNat - 8 - Si := by
      rw [Fragment.sub_toNat (x := rspOf m0 - 8#64) (n := Si) (by rw [e8]; omega), e8]
    rw [hr, NativeRustcX64.Sym.inRange_iff (by rw [eI]; omega), eI] at hx
    omega
  · rw [NativeRustcX64.Sym.inRange_iff (by rw [e16]; omega), e16] at hx
    omega

end

/-! ## The start's ghosts at the moved start -/

mutual

/-- A value whose reads are in the first three regions of `c0` (the frame, the execution, the steps' blocks), and that
reads no register. -/
def lowS : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | .load r o n => decide (r < 3) && match c0.rs[r]? with | some q => decide (o + n ≤ q.2) | none => false
  | .bin _ _ a b => lowS a && lowS b
  | .un _ _ a => lowS a
  | .ite c a b => lowB c && lowS a && lowS b
  | _ => false

/-- The same for a boolean. -/
def lowB : SBool → Bool
  | .lit _ => true
  | .not b => lowB b
  | .and b c | .or b c | .beq b c => lowB b && lowB c
  | .cmp _ _ a b => lowS a && lowS b
  | _ => false

end

omit [Host] in
private theorem sv_low : ∀ j < 56, lowS (sv Build.σ0 j) = true := by decide +kernel

section
variable {E E' : Env}

mutual

theorem eval_low (hv : E'.vars = E.vars) (hb : ∀ r, E'.base r = E.base r)
    (hl : ∀ r < 3, ∀ q, c0.rs[r]? = some q → ∀ o x, o + x ≤ q.2 → E'.load r o x = E.load r o x) :
    ∀ s, lowS s = true → Sym.eval E' s = Sym.eval E s
  | .lit _, _ => by simp only [Sym.eval]
  | .var _, _ => by simp only [Sym.eval, hv]
  | .ptr _ _, _ => by simp only [Sym.eval, hb]
  | .label _, _ => by simp only [Sym.eval]
  | .load r o x, h => by
    simp only [lowS, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i q hq
      simp only [Sym.eval]
      exact hl r h1 q hq o x (of_decide_eq_true h2)
    · cases h2
  | .bin _ _ a b, h => by
    simp only [lowS, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_low hv hb hl a h.1, eval_low hv hb hl b h.2]
  | .un _ _ a, h => by
    simp only [lowS] at h
    simp only [Sym.eval, eval_low hv hb hl a h]
  | .ite c a b, h => by
    simp only [lowS, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_lowB hv hb hl c h.1.1, eval_low hv hb hl a h.1.2, eval_low hv hb hl b h.2]

theorem eval_lowB (hv : E'.vars = E.vars) (hb : ∀ r, E'.base r = E.base r)
    (hl : ∀ r < 3, ∀ q, c0.rs[r]? = some q → ∀ o x, o + x ≤ q.2 → E'.load r o x = E.load r o x) :
    ∀ s, lowB s = true → SBool.eval E' s = SBool.eval E s
  | .lit _, _ => by simp only [SBool.eval]
  | .not b, h => by
    simp only [lowB] at h
    simp only [SBool.eval, eval_lowB hv hb hl b h]
  | .and b c, h | .or b c, h | .beq b c, h => by
    simp only [lowB, Bool.and_eq_true] at h
    simp only [SBool.eval, eval_lowB hv hb hl b h.1, eval_lowB hv hb hl c h.2]
  | .cmp _ _ a b, h => by
    simp only [lowB, Bool.and_eq_true] at h
    simp only [SBool.eval, eval_low hv hb hl a h.1, eval_low hv hb hl b h.2]

end

end

/-- **The ghosts of a start with the same registers** and the same bytes in the frame are the same. -/
theorem startG_same {it : BitVec 64}
    (hf : ∀ o < 2888, d'.get? (rspOf m0 + BitVec.ofNat 64 o) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 o)) :
    startG it { m0 with dmem := d' } = startG it m0 := by
  have hw : ∀ {b : BitVec 64}, (∀ i < 8, d'.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i)) →
      word d' b = word m0.dmem b :=
    fun h ↦ by unfold word; rw [NativeRustcX64.Sym.loadInt_congr h]
  have at' : ∀ {o : Nat}, o + 8 ≤ 2888 → ∀ i < 8, d'.get? (frameAt m0 o + BitVec.ofNat 64 i) = m0.dmem.get?
      (frameAt m0 o + BitVec.ofNat 64 i) :=
    fun {o} ho i hi ↦ by
      show d'.get? (rspOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 o +
          BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hf _ (by omega)
  have w0 : word d' (rspOf m0) = word m0.dmem (rspOf m0) := hw fun i hi ↦ hf i (by omega)
  have wE : proveBuildLoc.exec { m0 with dmem := d' } = proveBuildLoc.exec m0 := by
    show BitVec.ofNat 64 (wordOf d' (frameAt m0 192) 8) = BitVec.ofNat 64 (wordOf m0.dmem (frameAt m0 192) 8)
    rw [ProverAsm.Runtime.wordOf_congr (at' (o := 192) (by decide))]
  have w1 : word { m0 with dmem := d' }.dmem (frameAt { m0 with dmem := d' } 112) = word m0.dmem (frameAt m0 112) :=
      hw (at' (by decide))
  have fx : ∀ j, fixedG { m0 with dmem := d' } 8 j = fixedG m0 8 j := fun j ↦ by
    unfold fixedG
    show (if j = 16 then word d' (rspOf m0) else _) = _
    rw [w0]
    rfl
  funext j
  unfold startG
  rw [fx, wE, w1]
  rfl

/-- **The start's facts on its ghosts (`PB`) at a start with the same registers**, the same bytes in the frame and in
what the build reads. -/
theorem pb_same {it : BitVec 64} {g : Nat → BitVec 64} {x : MachineData}
    (hf : ∀ q, Fragment.InFrag m0 2888 q → d'.get? q = m0.dmem.get? q)
    (hreg : ∀ r ∈ buildReads proveBuildLoc m0, ∀ q, InRange r.1 r.2 q → d'.get? q = m0.dmem.get? q)
    (h : PB k it m0 g x) : PB k it { m0 with dmem := d' } g x := by
  have eG : startG it { m0 with dmem := d' } = startG it m0 := startG_same fun _ ho ↦ hf _ (rsp_frag (inR _ ho))
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h
  refine ⟨p1, by rw [eG]; exact p2, by rw [eG]; exact p3, p4, fun j hj h56 ↦ (p5 j hj h56).trans (Eq.symm ?_), p6⟩
  have hbase : ∀ r, (c0.envAt k (startG it { m0 with dmem := d' }) { m0 with dmem := d' }).base r =
      (c0.envAt k (startG it m0) m0).base r := fun r ↦ by
    rw [eG]; rfl
  refine eval_low (E := c0.envAt k (startG it m0) m0) (by rw [eG]; rfl) hbase (fun r hr q hq o x hox ↦ ?_) _
      (sv_low j h56)
  refine ProverAsm.Layout.TableFill.load_congr (hbase r) fun i hi ↦ ?_
  show d'.get? _ = m0.dmem.get? _
  have hio : o + i < q.2 := by omega
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · obtain rfl := Option.some.inj hq
    exact hf _ (inR _ hio)
  · obtain rfl := Option.some.inj hq
    exact hreg (proveBuildLoc.exec m0, 296) (by simp [buildReads]) _ (inR _ hio)
  · obtain rfl := Option.some.inj hq
    exact hreg (proveBuildLoc.blocks m0, 24) (by simp [buildReads]) _ (inR _ hio)

section
variable {it : BitVec 64} (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0
    (coldScratch tb off line0)
    m0) (hG : GoneOk S σ0 a m0 line0 gone)
  (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (B : BeforeSetup rt S σ0 tb off gone line m0 σ m)
      (M : Moved σ0 tb off gone m0 e d')
include F hG hreads B M

private theorem frame_moved (hq : Fragment.InFrag m0 2888 q) : d'.get? q = m0.dmem.get? q :=
  M.same_firm B (F.firm hG hreads ⟨_, List.mem_cons_self, F.frame_of (.inr hq)⟩)


/-- **The start's ghosts are the moved start's.** -/
theorem startG_moved : startG it { m0 with dmem := d' } = startG it m0 :=
  startG_same fun _ ho ↦ frame_moved F hG hreads B M (rsp_frag (inR _ ho))

/-- **The start's facts at the moved start.** -/
theorem pb_moved {g : Nat → BitVec 64} {x : MachineData} (h : PB k it m0 g x) : PB k it { m0 with dmem := d' } g x := by
  have hreg : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → ∀ q, InRange r.1 r.2 q → d'.get? q = m0.dmem.get? q :=
      fun hr q hq ↦
    M.same_firm B (F.firm hG hreads ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr)),
        hq⟩)
  have eG := startG_moved (it := it) F hG hreads B M
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h
  refine ⟨p1, by rw [eG]; exact p2, by rw [eG]; exact p3, p4, fun j hj h56 ↦ (p5 j hj h56).trans (Eq.symm ?_), p6⟩
  have hbase : ∀ r, (c0.envAt k (startG it { m0 with dmem := d' }) { m0 with dmem := d' }).base r =
      (c0.envAt k (startG it m0) m0).base r := fun r ↦ by
    rw [eG]; rfl
  refine eval_low (E := c0.envAt k (startG it m0) m0) (by rw [eG]; rfl) hbase (fun r hr q hq o x hox ↦ ?_) _
      (sv_low j h56)
  refine ProverAsm.Layout.TableFill.load_congr (hbase r) fun i hi ↦ ?_
  show d'.get? _ = m0.dmem.get? _
  have hio : o + i < q.2 := by omega
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · obtain rfl := Option.some.inj hq
    refine frame_moved F hG hreads B M ?_
    exact inR _ hio
  · obtain rfl := Option.some.inj hq
    exact hreg (r := (proveBuildLoc.exec m0, 296)) (by simp [buildReads]) _ (inR _ hio)
  · obtain rfl := Option.some.inj hq
    exact hreg (r := (proveBuildLoc.blocks m0, 24)) (by simp [buildReads]) _ (inR _ hio)

end

end

#guard_axioms kept_gone
#guard_axioms kept_unwritten
#guard_axioms pool_sep
#guard_axioms kept_same
#guard_axioms kept_some
#guard_axioms startG_moved
#guard_axioms pb_moved
#guard_axioms pb_same

end ProverAsm.Layout.X64.Build
