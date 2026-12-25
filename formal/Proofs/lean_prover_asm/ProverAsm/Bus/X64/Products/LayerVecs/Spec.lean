module

public import ProverAsm.Bus.X64.Products.LayerVecs.TStep

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>` meets its contract

`dropLayerVecs_spec`: the ingested code placed on the host meets `DropVecsSpec dropLayerVecsLabel
layerVecsHdrs`, given `free`'s contract with `Sr` bytes of stack and `Sr + 48` bytes for the glue.
Per tree: its start (`e_step`, `t_step`), the inner loop by the headers left (`inner`), the outer
test (`o_step`), and at the last the return or the tail call of `free` (`o2_step`). The glue has no
panic site.
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64.Finish
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (df_leaf eq64 sub64 add64 and64 envAt_vars)
open ProverX64V3Clmul.Field.Gf264x3F192Vec3

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

omit [Host] in
/-- Tree `t`'s outer pointer is its header's. -/
theorem pT_eq {t : Nat} {v : VecHdr} (hraw : RawVecAt m0.dmem (off (reg m0 .rdi) (24 * t)) v) : pT m0 t = v.ptr := by
  have := hraw.2.2
  rw [pT, ← off_off', show off (off (reg m0 .rdi) (24 * t)) 8 = off (reg m0 .rdi) (24 * t) + 8#64 from rfl, this,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A tree's start: its words, by its header's region. -/
theorem start_words (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {t : Nat} (ht : t < 3)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 (sT m0 t + 1) c P g st) (hc : DirtyF 48 c = true) (hrs : c.rs = baseRs t ++ [])
    (h5 : g 5 = reg m0 .rdi) (h20 : 0 < t → g 20 = off (reg m0 .rdi) (24 * t)) :
    (c.envAt k g st.data).load (hr t) 8 8 = pT m0 t ∧
      (c.envAt k g st.data).load (hr t) 16 8 = BitVec.ofNat 64 (nT m0 t) := by
  have hh := hdr_outer m0 ht
  obtain ⟨v, -, hraw, -⟩ := pre_hdr hpre hh
  obtain ⟨sz, hb⟩ := hr_region (k := k) (d := st.data) ht hrs h5 h20
  have hkx : sT m0 t + 1 ≤ sT m0 t + nT m0 t + 1 := by omega
  refine ⟨(hdr_words hpre hS hA hc hb hh hkx hraw).2.trans (pT_eq hraw).symm, ?_⟩
  rw [load_hdr hpre hS hA hc hb hh hkx (by decide), nT, ← off_off']

omit [Host] in
theorem len_test {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (hx : x = BitVec.ofNat 64 n) {b : Bool}
    (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = b) : (n = 0 ↔ b = true) := by
  rw [and64, eq64, hx] at h
  subst h
  constructor
  · rintro rfl; rfl
  · intro h
    have := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    simpa using this

/-! ## The steps -/

/-- **From the entry**: tree 0's outer test or first inner header. -/
theorem e_step (hp : Placed code k) (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', AtX k σ0 S vs m0 (sT m0 0 + nT m0 0 + 1) (cO 0) (PO rt σ0 vs m0 0) g' st') ∨
      (∃ g', AtX k σ0 S vs m0 (sT m0 0 + 0 + 1) (cH 0) (PH rt σ0 vs m0 0 0) g' st')) ⟨m0, Host.addrOf k⟩ := by
  have hA := e_at (k := k) hpre hS
  have h5 : gE m0 5 = reg m0 .rdi := hA.fixed.regs .rdi
  obtain ⟨hp8, hl16⟩ := start_words (t := 0) hpre hS (by decide) hA (by decide) cE_rs h5 (fun h => absurd h (by decide))
  have so : StartOk rt S σ0 vs m0 0 cE k (gE m0) ⟨m0, Host.addrOf k⟩ :=
    ⟨by decide, cE_rs, h5, base17 hA, fun h => absurd h (by decide), hp8, hl16, cE_regOk hpre, hA.p⟩
  have hlt : nT m0 0 < 2 ^ 64 := wordOf8_lt _ _
  rw [show hr 0 = 1 from rfl] at hl16
  obtain ⟨S0, S1, hw, hokO, hokH, hws0, hws1, hcvO, hcvH⟩ := wE_gen
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hn0 := (len_test hlt hl16 (b := true) (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)).mpr rfl
    exact .done _ (.inl (start_O hpre hS hA so hm hpc hokO hcvO hws0 rfl rfl rfl hn0))
  · have hn0 : nT m0 0 ≠ 0 := fun h0 => by
      have := (len_test hlt hl16 (b := false) (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)).mp h0
      cases this
    exact .done _ (.inr (start_H hpre hS hA so hm hpc hokH hcvH hws1 rfl rfl rfl hn0))

/-- **From tree `t`'s start**, `t = 1, 2`. -/
theorem t_step (hp : Placed code k) (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {t : Nat}
    (h1 : 1 ≤ t) (ht : t < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 (sT m0 t + 1) (cT t) (PT rt σ0 vs m0 t) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g' st') ∨
      (∃ g', AtX k σ0 S vs m0 (sT m0 t + 0 + 1) (cH t) (PH rt σ0 vs m0 t 0) g' st')) st := by
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  obtain ⟨h20, hinv⟩ := hA.p
  have hrs : (cT t).rs = baseRs t ++ [] := (List.append_nil _).symm
  have hdT : DirtyF 48 (cT t) = true := by match t, ht with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  obtain ⟨hp8, hl16⟩ := start_words hpre hS ht hA hdT hrs h5 (fun _ => h20)
  have so : StartOk rt S σ0 vs m0 t (cT t) k g st :=
    ⟨ht, hrs, h5, base17 hA, fun _ => h20, hp8, hl16, regOk_T hpre hA ht rfl rfl (fun _ => h20) le_rfl, hinv⟩
  have hlt : nT m0 t < 2 ^ 64 := wordOf8_lt _ _
  have ht0 : t ≠ 0 := by omega
  have hhr : hr t = 3 := by unfold hr; split <;> omega
  have hir : ir t = 4 := by unfold ir; split <;> omega
  have hlen : (baseRs t).length = 4 := by simp [baseRs, ht0]
  obtain ⟨S0, S1, hw, hokO, hokH, hws0, hws1, hcvO, hcvH⟩ := wT_gen h1 ht
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · rw [hhr] at hl16
    have hn0 := (len_test hlt hl16 (b := true) (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)).mpr rfl
    exact .done _ (.inl (start_O hpre hS hA so hm hpc (hlen ▸ hokO) hcvO hws0 rfl rfl rfl hn0))
  · rw [hhr] at hl16
    have hn0 : nT m0 t ≠ 0 := fun h0 => by
      have := (len_test hlt hl16 (b := false) (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)).mp h0
      cases this
    exact .done _ (.inr (start_H hpre hS hA so hm hpc (by rw [hhr, hir]; exact hokH) (by rw [hhr]; exact hcvH) hws1
      rfl rfl rfl hn0))

/-- **The inner loop**: from inner header `j` of tree `t`, its outer test. -/
theorem inner (hp : Placed code k) (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hfree : FreeSpec rt Sr)
    (hSr : Sr + 48 ≤ S) {t : Nat} (ht : t < 3) :
    ∀ n j g st, nT m0 t - j = n → AtX k σ0 S vs m0 (sT m0 t + j + 1) (cH t) (PH rt σ0 vs m0 t j) g st →
      Eventually (step1 Host.exe)
        (fun st' => ∃ g', AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g' st') st := by
  have hS : 48 ≤ S := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j g st hn hA
    have hj := hA.p.1
    refine Eventually.bind (h_step hp hpre hfree hSr ht hA) fun st' h => ?_
    rcases h with h | ⟨g', h⟩ | ⟨g', h⟩
    · exact .done _ h
    · exact ih (nT m0 t - (j + 1)) (by omega) (j + 1) g' st' rfl h
    · refine Eventually.bind (c_step hp hpre hS ht h) fun st'' h' => ?_
      rcases h' with h' | ⟨g'', h'⟩
      · exact .done _ h'
      · exact ih (nT m0 t - (j + 1)) (by omega) (j + 1) g'' st'' rfl h'

/-- **The last outer test**: the return, or the tail call of `free` on the last outer buffer. -/
theorem o2_step (hp : Placed code k) (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hfree : FreeSpec rt Sr)
    (hSr : Sr + 48 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 (sT m0 2 + nT m0 2 + 1) (cO 2) (PO rt σ0 vs m0 2) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 vs m0) st := by
  have hS : 48 ≤ S := by omega
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hX : ∀ a, Xk (hsOf m0) vs (sT m0 2 + nT m0 2 + 1) a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have co := cutOk (t := 2) (by decide)
  obtain ⟨h0O, -, hlO, hdO, -, -, -, -⟩ := co.got (cO 2) (by simp)
  obtain ⟨h22, h20, h23, σ, hdf, hσ, hl⟩ := hA.p
  have hh := hdr_outer m0 (t := 2) (by decide)
  obtain ⟨v, hv, hraw, -⟩ := pre_hdr hpre hh
  have hreg := regOk_O (kx := sT m0 2 + nT m0 2 + 1) (d := st.data) hpre hA (by decide) co.oRs hlO h20 h23 le_rfl
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  obtain ⟨sz, hbR⟩ := hr_region (k := k) (d := st.data) (t := 2) (by decide) co.oRs h5 h20
  obtain ⟨hcap, -⟩ := hdr_words hpre hS hA hdO hbR hh (Nat.le_refl _) hraw
  rw [show hr 2 = 3 from rfl] at hcap
  have hL : (hsOf m0).length = sT m0 2 + nT m0 2 + 1 := hdrs_length m0
  have hall : blk (hsOf m0) vs (sT m0 2 + nT m0 2 + 1) = vecBlocks (hsOf m0) vs := blk_all _ _ (by omega)
  obtain ⟨S0, S1, hw, hexit, htail, hws0, hws1, hrdi⟩ := wO2_gen
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no capacity: the return
    have hc0 : v.cap = 0 := (cap_test (b := true) (by have := hc.1; simpa only [SBool.eval, Sym.eval, hcap]
      using this)).mpr rfl
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) hexit
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) hws0 rfl
      (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    refine .done _ ⟨e1, e2, σ, post_of hpre e3 (so_of hpre hS hA h0O (l := (cO 2).dirty ++ []) (by decide) e4) hσ',
      (df_leaf hm).trans hdf, ?_⟩
    rw [← hall, blk_skip hh hv hc0]
    exact hl
  · -- the tail call of `free` on the last outer buffer
    have hc0 : v.cap ≠ 0 := fun h0 => by
      have := (cap_test (b := false) (by have := hc.1; simpa only [SBool.eval, Sym.eval, hcap] using this)).mp h0
      cases this
    obtain ⟨e1, e2, e3, e4⟩ := At2.tail hA hm (lim := []) htail
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) hws1 rfl
      (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hblk := block_ne (n := 24) hc0
    have hbm : (v.ptr, 24 * v.cap.toNat) ∈ v.block 24 := by rw [hblk]; exact List.mem_singleton_self _
    have hpos : 0 < 24 * v.cap.toNat := by
      have : v.cap.toNat ≠ 0 := fun h => hc0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    obtain ⟨hlive, hmap, hnw⟩ := blk_live hpre hh hv hl hbm hpos
    have hmemV : (v.ptr, 24 * v.cap.toNat) ∈ vecBlocks (hsOf m0) vs := by
      rw [← hall, blk_succ_of hh hv]; exact List.mem_append_right _ hbm
    have hrdi1 : reg st'.data .rdi = v.ptr := by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hrdi]
      show g 22 = _
      rw [h22, pT_eq hraw]
    have hk : Kept m0.dmem st'.data.dmem := e3.2
    have hdf' : st'.data.df = false := (df_leaf hm).trans hdf
    have hso := so_of hpre hS hA h0O (l := (cO 2).dirty ++ []) (by decide) e4
    have hpost0 := post_of hpre e3 hso hσ'
    have hsr : ∀ a, scratchRet st'.data Sr a → scratchRet m0 S a := fun a ha => by
      unfold scratchRet at ha ⊢
      rw [e1] at ha
      rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at ha
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
      omega
    have hPc : RtPre rt Sr σ st'.data := by
      refine ⟨⟨by rw [e1]; omega, by rw [e1]; omega, fun i hi => ?_⟩, hσ'.1, hσ'.2.1,
        fun a ha => hσ'.not_stack hrt hX (hsr a ha), hσ'.2.2.1,
        fun l hl i hi ha => hrt.2.2.2.2.2 l hl i hi (hsr _ ha)⟩
      have := hk _ (hrt.1.2.2 (S - Sr + i) (by omega))
      have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - Sr + i) =
          rspOf st'.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [e1, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
          toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
        omega
      rwa [he] at this
    have hq0 : v.ptr ≠ 0 := (hσ'.2.1.2.2 _ hlive).2.2.1
    obtain ⟨d, pc⟩ := st'
    simp only at hpc
    subst hpc
    refine Eventually.mono (hfree σ (24 * v.cap.toNat) d
      ⟨⟨hPc, .inr ⟨hrdi1 ▸ hlive, hrdi1 ▸ hmap.of_kept hk, hrdi1 ▸ hnw⟩⟩, hdf'⟩) fun st2 h => ?_
    obtain ⟨hpc2, hrsp2, ⟨σ1, hal1⟩, hdf2⟩ := h
    rw [hrdi1] at hal1
    obtain ⟨-, hp1, hl1⟩ : v.ptr ≠ 0 ∧ RtPost rt Sr σ σ1 (InRange v.ptr (24 * v.cap.toNat)) d st2.data ∧
        σ1.live = σ.live.erase (v.ptr, 24 * v.cap.toNat) := by
      rcases hal1 with ⟨h0, -, -⟩ | h
      · exact absurd h0 hq0
      · exact h
    refine ⟨hpc2.trans e2, by rw [hrsp2, e1], σ1,
      RtPost.trans hpost0 hp1 e1 (by omega) (fun a h => ⟨_, hmemV, h⟩) hS0, hdf2, ?_⟩
    rw [← hall, blk_succ_of hh hv, hblk, hl1, List.append_assoc, List.singleton_append]
    exact hl.trans (List.Perm.append_left _ (List.perm_cons_erase hlive))

/-- **`drop_glue::<[Vec<Vec<F192>>; 3]>` meets its contract**, with `free`'s contract for `Sr` bytes of
stack and `Sr + 48` bytes for the glue. -/
theorem dropLayerVecs_spec (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 48 ≤ S) :
    DropVecsSpec dropLayerVecsLabel layerVecsHdrs rt S := by
  intro σ0 vs m0 hpre
  have hS : 48 ≤ S := by omega
  have hl : Kraken.label! dropLayerVecsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have tree : ∀ t, t < 3 → ∀ st,
      ((∃ g', AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g' st) ∨
        (∃ g', AtX k σ0 S vs m0 (sT m0 t + 0 + 1) (cH t) (PH rt σ0 vs m0 t 0) g' st)) →
      Eventually (step1 Host.exe)
        (fun st' => ∃ g', AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g' st') st :=
    fun t ht st h => h.elim (fun h => .done _ h) fun ⟨g, h⟩ => inner hp hpre hfree hSr ht _ 0 g st rfl h
  refine Eventually.bind (Eventually.bind (e_step hp hpre hS) (tree 0 (by decide))) fun st ⟨g, h⟩ => ?_
  refine Eventually.bind (o_step hp hpre hfree hSr (by decide) h) fun st ⟨g, h⟩ => ?_
  refine Eventually.bind (Eventually.bind (t_step hp hpre hS (by decide) (by decide) h) (tree 1 (by decide)))
    fun st ⟨g, h⟩ => ?_
  refine Eventually.bind (o_step hp hpre hfree hSr (by decide) h) fun st ⟨g, h⟩ => ?_
  refine Eventually.bind (Eventually.bind (t_step hp hpre hS (by decide) (by decide) h) (tree 2 (by decide)))
    fun st ⟨g, h⟩ => ?_
  exact o2_step hp hpre hfree hSr h

end

end

/-- info: 'ProverAsm.Bus.X64.Products.LayerVecs.dropLayerVecs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dropLayerVecs_spec

end ProverAsm.Bus.X64.Products.LayerVecs
