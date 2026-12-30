module

public import ProverX64V3Clmul.Shim.StartK.HoleForms
public import ProverX64V3Clmul.Shim.StartK.FGExt

/-!
# `start`'s phase G: an entry pushed into its stream (`ext` to `pushE`)

`extend_trusted` filled the entry's `Vec<F192>` at `352(%rsp)`; the leaf calls
`push_mut::<Vec<F192>>` on the stream's `Vec<Vec<F192>>` at `264(%rsp)`, which copies the column's
24 bytes to the buffer's slot `j` (`PushMutSpecH`, size 24).
- `colBytes`: the column's bytes, as ghosts `69`, `70`, `99` hold them;
- `lensOf_lt`: a value count left, `j` below the stream's count;
- `innerBlocks_push`: a stream's columns' buffers with one column more;
- `ext_pushE`: `push_mut`'s call, at `pushE`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- `push_mut`'s results' words: the stream's `Vec` at `264(%rsp)` (ghosts `95` to `97`). -/
def pushEM : List (Nat × Nat × Nat) := [(0, 272, 95), (0, 280, 96), (0, 288, 97)]

/-- The column's 24 bytes, as ghosts `69`, `70`, `99` hold them. -/
def colBytes (g : Nat → BitVec 64) : List UInt8 :=
  (List.range 24).map fun t ↦ byteOf (g ([69, 70, 99].getD (t / 8) 0)) (t % 8)

theorem colBytes_length (g : Nat → BitVec 64) : (colBytes g).length = 24 := by
  simp [colBytes]

theorem colBytes_get (g : Nat → BitVec 64) {t : Nat} (ht : t < (colBytes g).length) :
    (colBytes g)[t] = byteOf (g ([69, 70, 99].getD (t / 8) 0)) (t % 8) := by
  simp [colBytes]

/-- `ext`'s words holding the column. -/
theorem ext_colWords : ∀ k < 3, slotW (352 + 8 * k) (.var ([69, 70, 99].getD k 0)) ∈ ext.words := by
  decide

/-- **A stream's columns' buffers with one column more**: the first `j` as in `d` (their headers
kept), the new column's. -/
theorem innerBlocks_push {d d' : DataMem} {v : BitVec 64} {j : Nat} (hag : AgreeAt d d' v (24 * j)) :
    innerBlocks d' v 0 (j + 1) = innerBlocks d v 0 j ++
      vecBlock 24 (fieldOf d' (v + BitVec.ofNat 64 (24 * j)) 0)
        (fieldOf d' (v + BitVec.ofNat 64 (24 * j)) 1) := by
  rw [← innerBlocks_congr hag]
  unfold innerBlocks
  rw [List.range'_concat, List.flatMap_append, List.flatMap_singleton, Nat.zero_add, Nat.one_mul]

/-- A buffer's byte off the slot `j` of 24 bytes. -/
theorem slot24_notin {p cap j t : Nat} (hnw : p + 24 * cap < 2 ^ 64) (hj : j < cap)
    (ht : t < 24 * cap) (hout : t < 24 * j ∨ 24 * j + 24 ≤ t) :
    ¬ InRange (BitVec.ofNat 64 p + BitVec.ofNat 64 (24 * j)) 24
      (BitVec.ofNat 64 p + BitVec.ofNat 64 t) := by
  have hp : (BitVec.ofNat 64 p).toNat = p := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega), hp]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hp]
  omega

section
variable [Host] {c : SC}

/-- **A value count left**: `j` below the stream's count. -/
theorem lensOf_lt {k ke j len : Nat} {lens : List Nat} (h : lensOf c k ke j = len :: lens) :
    j < (c.A.streams[k]!).2 := by
  have hl := congrArg List.length h
  unfold lensOf at hl
  simp only [List.length_drop, List.length_take, List.length_cons] at hl
  omega

/-- **`push_mut`** of the entry's column on the stream's `Vec`: the stream one entry longer, at
`pushE`. -/
theorem ext_pushE (h : SHyp c)
    (hpush : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 c.rt c.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c ext (PExt c) g s) {s1 : MachineState}
    (hm : Match (ext.envAt c.k g s.data) wExt.S0 s1.data)
    (hpc : Stop.Ok (ext.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 512)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c pushE (PPushE c) (gC σExt0_pushE [] pushEM (ext.envAt c.k g s.data) s2.data)
        s2) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, j, len, lens, es, hLE, hlens, hkvl, h41, h40, h97,
    h69, h99, h70, hcol, hE⟩ := hA.p
  obtain ⟨⟨hk, h84, h85⟩, hidx, hle, hes, h87, h92, h39, h38, hNS, h95, h96, h96a, hcapS, hbody,
    hG⟩ := hE
  have henv : (ext.envAt c.k g s.data).vars = g := rfl
  have hjn : j < (c.A.streams[k]!).2 := lensOf_lt hlens
  have hlens' : lens = lensOf c k ke (j + 1) :=
    (List.cons.inj (hlens.symm.trans (lensOf_cons hjn hle))).2
  have hrs : ext.rs.take 6 = baseRs := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0⟩ := ckExt0_pushE
  have hw := callOk2_ww hok
  have hclim : limOk ext [(0, 272, 296)] = true := by decide +kernel
  have hfr0 : (ext.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 rfl hA.fixed s.data _
  have hb0 : (ext.envAt c.k g s.data).base 0 = c.base := Env.base_eq hfr0
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 272 := leaf_ptr0 rfl hA.fixed hm hrdi0
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 360 := leaf_ptr0 rfl hA.fixed hm hrsi0
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  ------------------------------------------------------------------ the stream's buffer
  have hn0 : (g 95).toNat ≠ 0 := by omega
  have hjn' : j < (g 95).toNat := by omega
  set X := nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
    wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat with hXd
  set V := vecBlock 1 (g 89).toNat (g 90).toNat with hVd
  set I := innerBlocks s.data.dmem (g 96) 0 (g 97).toNat with hId
  set Cb := vecBlock 24 (g 69).toNat (g 70).toNat with hCbd
  set Bf : HeapBlock := (BitVec.ofNat 64 (g 96).toNat, 24 * (g 95).toNat) with hBfd
  have hBfv : vecBlock 24 (g 95).toNat (g 96).toNat = [Bf] := by
    unfold vecBlock; simp only [hn0, ↓reduceIte]; rfl
  have htodo : X ++ (V ++ I ++ vecBlock 24 (g 95).toNat (g 96).toNat ++ Cb) =
      X ++ (V ++ I ++ [Bf] ++ Cb) := by rw [hBfv]
  have hbase := hG.base
  rw [htodo] at hbase
  obtain ⟨-, ⟨σ0, hn0', ht0, -⟩, -, -, -⟩ := hbase
  have hBf : Bf ∈ X ++ (V ++ I ++ [Bf] ++ Cb) :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _)))
  have hBfl := (ht0.2 Bf hBf).1
  have hBfm := hn0'.2.1.2.2 Bf hBfl
  have hpt : (BitVec.ofNat 64 (g 96).toNat).toNat = (g 96).toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (g 96).isLt
  have hpnw : (g 96).toNat + 24 * (g 95).toNat < 2 ^ 64 := by
    have h' : (BitVec.ofNat 64 (g 96).toNat).toNat + 24 * (g 95).toNat < 2 ^ 64 :=
      hBfm.2.2.2.2.2
    rwa [hpt] at h'
  set slotA : BitVec 64 := BitVec.ofNat 64 (g 96).toNat + BitVec.ofNat 64 (24 * j) with hslotd
  have hslotnw : NoWrap slotA 24 := by
    unfold NoWrap
    rw [hslotd, toNat_add_ofNat _ _ (by omega), hpt]
    omega
  have hslot_eq : ∀ t, slotA + BitVec.ofNat 64 t = Bf.1 + BitVec.ofNat 64 (24 * j + t) := fun t ↦
    ProverAsm.Model.End.Repr.addr_add _ _ _
  let T : BitVec 64 → Prop := fun a ↦ InRange slotA 24 a
  have hT : ∀ a, T a → c.rc.Fresh a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hslotnw ha
    rw [hslot_eq]
    exact (ht0.2 Bf hBf).2.1 _ (by show 24 * j + t < 24 * (g 95).toNat; omega)
  have hnd : (X ++ (V ++ I ++ [Bf] ++ Cb)).Nodup := ht0.1
  have hnotT : ∀ b ∈ X ++ (V ++ I ++ [Bf] ++ Cb), b ≠ Bf → ∀ i < b.2,
      ¬ T (b.1 + BitVec.ofNat 64 i) := fun b hb hne i hi hT' ↦ by
    obtain ⟨t, ht, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hslotnw hT'
    rw [hslot_eq] at he
    exact live_apart hn0'.2.1 (ht0.2 b hb).1 hBfl hne hi
      (show 24 * j + t < 24 * (g 95).toNat by omega) he
  have hBfL : Bf ∈ V ++ I ++ [Bf] ++ Cb :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hndL : (V ++ I ++ [Bf] ++ Cb).Nodup := (List.nodup_append.mp hnd).2.1
  have hnd3 : (V ++ I ++ [Bf]).Nodup := (List.nodup_append.mp hndL).1
  have hne_X : ∀ b ∈ X, b ≠ Bf := fun b hb he ↦
    List.disjoint_of_nodup_append hnd hb (he ▸ hBfL)
  have hne_VI : ∀ b ∈ V ++ I, b ≠ Bf := fun b hb he ↦
    List.disjoint_of_nodup_append hnd3 hb (he ▸ List.mem_singleton_self _)
  have hne_Cb : ∀ b ∈ Cb, b ≠ Bf := fun b hb he ↦
    List.disjoint_of_nodup_append hndL (List.mem_append_right _ (List.mem_singleton_self Bf))
      (he ▸ hb)
  -- The leaf keeps the stream's header and the column at `352(%rsp)`.
  have hlimO : ∀ o, 8 ≤ o → o < fsz + 8 →
      ¬ InLim (ext.envAt c.k g s.data) [(0, 0, 8)] (c.base + BitVec.ofNat 64 o) := fun o h8 ho ↦
    frame_not_lim h hrs hA.fixed (by decide) ho (by
      intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp only; omega)
  have hfsel : ∀ (d : DataMem), (∀ i, 272 ≤ i → i < 296 →
      d.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i)) →
      fieldOf d (c.base + BitVec.ofNat 64 272) 0 = (g 95).toNat ∧
        fieldOf d (c.base + BitVec.ofNat 64 272) 1 = (g 96).toNat ∧
        fieldOf d (c.base + BitVec.ofNat 64 272) 2 = (g 97).toNat := fun d hd ↦ by
    rw [fieldOf_frame d 272 1, fieldOf_frame d 272 2]
    refine ⟨frame_field (A := ext) (X := 264) rfl hA (by decide) fun i hi ↦ hd _
        (by simp only [slot]; omega) (by simp only [slot]; omega),
      frame_field (A := ext) (X := 272) rfl hA (by decide) fun i hi ↦ hd _
        (by simp only [slot]; omega) (by simp only [slot]; omega),
      frame_field (A := ext) (X := 280) rfl hA (by decide) fun i hi ↦ hd _
        (by simp only [slot]; omega) (by simp only [slot]; omega)⟩
  -- The column's 24 bytes at `352(%rsp)`.
  have hsrc : ∀ t < 24, s.data.dmem.get? (c.base + BitVec.ofNat 64 360 + BitVec.ofNat 64 t) =
      some (byteOf (g ([69, 70, 99].getD (t / 8) 0)) (t % 8)) := fun t ht ↦ by
    rw [ProverAsm.Model.End.Repr.addr_add,
      show 360 + t = slot (352 + 8 * (t / 8)) + t % 8 by simp only [slot]; omega]
    exact cut_byte rfl hA (ext_colWords (t / 8) (by omega)) (Nat.mod_lt _ (by decide))
  have hcolW : u64At s.data.dmem (c.base + BitVec.ofNat 64 360) 0 = (g 69).toNat ∧
      u64At s.data.dmem (c.base + BitVec.ofNat 64 360) 8 = (g 70).toNat := by
    refine ⟨?_, ?_⟩
    · show fieldOf s.data.dmem (c.base + BitVec.ofNat 64 (slot 352)) 0 = _
      exact frame_field (A := ext) (X := 352) rfl hA (by decide) fun _ _ ↦ rfl
    · show fieldOf s.data.dmem (c.base + BitVec.ofNat 64 360) 1 = _
      rw [fieldOf_frame]
      exact frame_field (A := ext) (X := 360) rfl hA (by decide) fun _ _ ↦ rfl
  refine plain_call h hrs rfl hA hG.base (fun r _ _ h6 hr ↦ absurd (regions_lt hr)
      (by show ¬ r < 6; omega)) hm hpc hw hlim hrsp0 (fun σ ↦ hpush σ (colBytes g)) rfl (res := [])
    (resM := pushEM) hok (by decide) rfl rfl hcv hclim (by decide) (T := T) hT (fun _ ↦ [])
    (fun σ hn ht hpre hdf hkp hrsp hsame hag ↦ ?_) fun σ d2 hb1 hn1 hsame hb2 hfr hblk _ hq ↦ ?_
  · ------------------------------------------------------------------ the precondition, the post
    obtain ⟨f0, f1, f2⟩ := hfsel s1.data.dmem fun i h1 h2 ↦ hsame _ (hlimO i (by omega) (by omega))
    rw [htodo] at ht
    have hBfl1 : Bf ∈ σ.live := (ht.2 Bf hBf).1
    have hBfm1 := hn.2.1.2.2 Bf hBfl1
    have hfresh : ∀ i < 24 * (g 95).toNat, c.rc.Fresh (Bf.1 + BitVec.ofNat 64 i) := (ht.2 Bf hBf).2.1
    obtain ⟨hmV, hnwV, hapV, hnoV, hgV⟩ :=
      obj_frame h hn hkp hrsp (o := 272) (n := 24) (by decide) (by decide) (by decide)
    obtain ⟨-, hnwR, hapR, hnoR, hgR⟩ :=
      obj_frame h hn hkp hrsp (o := 360) (n := 24) (by decide) (by decide) (by decide)
    have hnwB : NoWrap Bf.1 Bf.2 := hBfm1.2.1
    have hnwS : NoWrap (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap
      rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hfrB : ∀ {o n : Nat}, 0 < n → o + n ≤ fsz + 8 →
        Apart (c.base + BitVec.ofNat 64 o) n Bf.1 Bf.2 :=
      fun hn0' hon ↦ apart_of_bytes (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        hnwB hn0' (by show 0 < 24 * (g 95).toNat; omega) fun i hi hin ↦
          (held_inFrame h (inFrame_of h hn0' hon hin)).not_fresh (hfresh i hi)
    have hBS : Apart Bf.1 Bf.2 (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) :=
      apart_symm (apart_of_bytes hnwS hnwB (by omega) (by show 0 < 24 * (g 95).toNat; omega)
        fun i hi hin ↦ scratchRet_not_fresh h hrsp hin (hfresh i hi))
    refine ⟨⟨⟨hdf, hpre, fun q hq ↦ ?_, ?_⟩, colBytes_length g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      subst hq
      rw [hrdi]
      exact ⟨hmV, hnwV, hapV, hnoV, hgV⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil]
      exact List.pairwise_singleton _ _
    · rw [hrsi]
      intro t ht'
      have ht24 : t < 24 := colBytes_length g ▸ ht'
      rw [ProverAsm.Model.End.Repr.addr_add, hsame _ (hlimO (360 + t) (by omega) (by omega)),
        ← ProverAsm.Model.End.Repr.addr_add, hsrc t ht24, colBytes_get g ht']
    · rw [hrdi, f0, f2, h97]; omega
    · rw [hrdi, f0]; omega
    · rw [hrdi, f0, f1]; exact hBfl1
    · -- The four regions apart.
      rw [hrsi, hrdi, f0, f1]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr
        ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [hnwR, hnwB, hnwV, hnwS]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hfrB (o := 360) (n := 24) (by decide) (by decide)
        · dsimp only
          unfold Apart
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
          omega
        · exact hapR
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl
        · exact apart_symm (hfrB (o := 272) (n := 24) (by decide) (by decide))
        · exact hBS
      · simp only [List.mem_singleton] at hr
        subst hr
        exact hapV
    · rintro q ⟨r, hr, hq⟩
      simp only [List.mem_singleton] at hr
      subst hr
      rw [hrsi] at hq
      obtain ⟨t, ht', rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwR hq
      exact hnoR t ht'
    · rw [hrsi]; exact hgR
    · -- The post: `push_mut` writes the header and the slot, allocates nothing.
      rintro m' ⟨hdf', σ', hrp, hng, hlive, -, -, -, -, hH⟩
      refine ⟨hdf', hH, σ', _, hrp, fun a ha ↦ ?_, hng, by rw [hlive]; rfl, List.nodup_nil,
        fun _ hb ↦ (List.not_mem_nil hb).elim⟩
      rcases ha with ha | ha
      · refine .inl ⟨(0, 272, 296), by simp, c.base, fsz + 8, hfr0, ?_⟩
        have hx : (c.base + BitVec.ofNat 64 272).toNat = c.base.toNat + 272 :=
          toNat_add_ofNat _ _ (by omega)
        rw [hrdi, inRange_iff (by omega), hx] at ha
        exact ⟨by simp only; omega, by simp only; omega⟩
      · refine .inr ?_
        rw [hrdi, f1, f2, h97] at ha
        exact ha
  · ------------------------------------------------------------------ `pushE`'s facts
    obtain ⟨hdf', σ', hrp, hng, hlive, hf0, hf1, hf2, hby, hH⟩ := hq
    obtain ⟨f0, f1, f2⟩ := hfsel s1.data.dmem fun i h1 h2 ↦ hsame _ (hlimO i (by omega) (by omega))
    rw [hrdi] at hf0 hf1 hf2 hby
    rw [f1, f2, h97] at hby
    rw [f2, h97] at hf2
    rw [f0] at hf0
    rw [f1] at hf1
    rw [htodo] at hblk hb2
    have hkd : KeptRel (rtRel c.σ₀.own) c.m0.dmem d2.dmem := hk1.trans_rt hrp.keep (fun _ h ↦ h) hn1.2.2.2
    -- The hint map's header kept.
    have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := fun i hi ↦ by
      show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact frame_keep2 h hrs hA.fixed (by decide) (by decide) hfr (by simp only [slot]; omega)
        (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp only [slot]; omega)
        (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp only [slot]; omega)
    -- The blocks off the slot kept.
    have hkeep : ∀ b ∈ X ++ (V ++ I ++ [Bf] ++ Cb), b ≠ Bf → AgreeAt s.data.dmem d2.dmem b.1 b.2 :=
      fun b hb hne i hi ↦ hblk b hb i hi (hnotT b hb hne i hi)
    have hel : AgreeAt s.data.dmem d2.dmem (BitVec.ofNat 64 (g 96).toNat) (24 * j) := fun i hi ↦
      hblk Bf hBf i (by show i < 24 * (g 95).toNat; omega) fun hT' ↦
        slot24_notin hpnw hjn' (by omega) (.inl hi) hT'
    rw [← hslotd] at hby
    have hmv : Moved s.data.dmem d2.dmem (c.base + BitVec.ofNat 64 360) slotA 24 := fun t ht ↦ by
      have hb' := hby t (by rw [colBytes_length]; exact ht)
      rw [hb', colBytes_get g (by rw [colBytes_length]; exact ht), hsrc t ht]
    have hVag : ∀ b ∈ V, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hb)))) (hne_VI b (List.mem_append_left _ hb))
    have hIag : ∀ b ∈ I, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hb)))) (hne_VI b (List.mem_append_right _ hb))
    have hCbag : ∀ b ∈ Cb, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_right _ (List.mem_append_right _ hb)) (hne_Cb b hb)
    have hXag : ∀ b ∈ X, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_left _ hb) (hne_X b hb)
    -- The new column, moved from `352(%rsp)` to the slot.
    have hcol2 : ProverAsm.Model.End.Repr.ColAt d2.dmem slotA
        ((c.ct.values.drop kv |>.take len).map eOf) := by
      unfold ProverAsm.Model.End.Repr.ColAt at hcol ⊢
      refine VecIn.move hcol hmv (by decide) (fun h0 ↦ ?_) fun j' hj' hae hx ↦ ?_
      · show AgreeAt s.data.dmem d2.dmem
          (BitVec.ofNat 64 (u64At s.data.dmem (c.base + BitVec.ofNat 64 360) 8))
          (24 * u64At s.data.dmem (c.base + BitVec.ofNat 64 360) 0)
        have h0' : u64At s.data.dmem (c.base + BitVec.ofNat 64 360) 0 ≠ 0 := h0
        rw [hcolW.1] at h0' ⊢
        rw [hcolW.2]
        exact hCbag (BitVec.ofNat 64 (g 70).toNat, 24 * (g 69).toNat)
          (by rw [hCbd]; unfold vecBlock; simp [h0'])
      · obtain ⟨x0, x1, x2⟩ := hx
        exact ⟨by rw [hae.u64 (by omega)]; exact x0, by rw [hae.u64 (by omega)]; exact x1,
          by rw [hae.u64 (by omega)]; exact x2⟩
    -- The old columns, their headers before the slot.
    obtain ⟨hl, hc63, hp0, hpal, hel'⟩ := hbody
    have hbodyJ : VecBody s.data.dmem 24 8 (ProverAsm.Model.End.Repr.ColAt s.data.dmem) j
        (g 96).toNat es := ⟨by omega, by omega, hp0, hpal, hel'⟩
    obtain ⟨hbJ2, -⟩ := streamVec_frame (d' := d2.dmem) (p := g 96) hbodyJ fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · refine hIag b ?_
        rw [hId, h97, ← hes]; exact hb
      · unfold vecBlock at hb
        split at hb
        · cases hb
        · rw [List.mem_singleton] at hb
          subst hb
          exact hel
    have h96o : BitVec.ofNat 64 (g 96).toNat = g 96 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hsl : g 96 + BitVec.ofNat 64 (24 * j) = slotA := by rw [hslotd, h96o]
    have hcb : vecBlock 24 (fieldOf d2.dmem (g 96 + BitVec.ofNat 64 (24 * j)) 0)
        (fieldOf d2.dmem (g 96 + BitVec.ofNat 64 (24 * j)) 1) = Cb := by
      rw [hsl, hmv.field (k := 0) (by decide), hmv.field (k := 1) (by decide)]
      show vecBlock 24 (u64At s.data.dmem (c.base + BitVec.ofNat 64 360) 0)
        (u64At s.data.dmem (c.base + BitVec.ofNat 64 360) 8) = Cb
      rw [hcolW.1, hcolW.2]
    have hI3 : innerBlocks d2.dmem (g 96) 0 (j + 1) = I ++ Cb := by
      rw [innerBlocks_push (by rw [← h96o]; exact hel), hcb, hId, h97]
    have hbody2 : VecBody d2.dmem 24 8 (ProverAsm.Model.End.Repr.ColAt d2.dmem) (g 95).toNat
        (g 96).toNat (es ++ [(c.ct.values.drop kv |>.take len).map eOf]) := by
      obtain ⟨-, -, -, -, hel2⟩ := hbJ2
      refine ⟨by rw [List.length_append, List.length_singleton]; omega, hc63, hp0, hpal,
        fun j' hj' ↦ ?_⟩
      rw [List.length_append, List.length_singleton] at hj'
      by_cases hjl : j' < j
      · rw [List.getElem_append_left (by omega)]
        exact hel2 j' (by omega)
      · have hj'' : j' = j := by omega
        subst hj''
        rw [List.getElem_append_right (by omega)]
        simp only [hes, Nat.sub_self, List.getElem_singleton]
        refine ⟨fun i hi ↦ ?_, hcol2⟩
        have hb' := hby i (by rw [colBytes_length]; exact hi)
        show (d2.dmem.get? (slotA + BitVec.ofNat 64 i)).isSome
        rw [hb']
        rfl
    -- `SBase` with the new column's buffer among the stream's.
    have hb2a : SBase c (X ++ (V ++ I ++ [Bf] ++ Cb)) d2 := by
      have e : X ++ (V ++ I ++ [Bf] ++ Cb) ++ [] = X ++ (V ++ I ++ [Bf] ++ Cb) := List.append_nil _
      rw [← e]; exact hb2
    have hp : (X ++ (V ++ I ++ [Bf] ++ Cb)).Perm (X ++ (V ++ (I ++ Cb) ++ [Bf])) := by
      refine List.Perm.append_left X ?_
      rw [List.append_assoc V I [Bf], List.append_assoc V (I ++ [Bf]) Cb,
        List.append_assoc V (I ++ Cb) [Bf]]
      refine List.Perm.append_left V ?_
      rw [List.append_assoc I [Bf] Cb, List.append_assoc I Cb [Bf]]
      exact List.Perm.append_left I List.perm_append_comm
    have hb2' : SBase c (X ++ (V ++ (I ++ Cb) ++ [Bf])) d2 := SBase.perm hp hb2a
    have hG2 := (GCore.frame hG (fun b hb i hi ↦ hXag b hb i hi) hhdr hb2').1
    -- The ghosts after the call.
    have hwd : ∀ o, 8 ≤ o → o + 8 ≤ fsz + 8 →
        (word d2.dmem (c.base + BitVec.ofNat 64 o)).toNat =
          fieldOf d2.dmem (c.base + BitVec.ofNat 64 o) 0 := fun o h8 ho ↦ by
      rw [fieldOf_zero]
      exact word_toNat' fun i hi ↦ by
        rw [ProverAsm.Model.End.Repr.addr_add]; exact held_kept hkd (held_frame h (by omega))
    have henv' : ∀ i, i ≠ 95 → i ≠ 96 → i ≠ 97 →
        gC σExt0_pushE [] pushEM (ext.envAt c.k g s.data) d2 i = g i := fun i a1 a2 a3 ↦ by
      rw [gC_sv rfl (by simp [pushEM, a1.symm, a2.symm, a3.symm])]
      unfold sv σExt0_pushE
      by_cases e87 : i = 87
      · subst e87; rfl
      by_cases e92 : i = 92
      · subst e92; rfl
      rw [lookup_none (by simp; omega)]
      rfl
    have g95 : gC σExt0_pushE [] pushEM (ext.envAt c.k g s.data) d2 95 = g 95 := by
      apply BitVec.eq_of_toNat_eq
      rw [gC_mem (q := (0, 272, 95)) rfl rfl, hb0, hwd 272 (by omega) (by omega), hf0]
    have g96 : gC σExt0_pushE [] pushEM (ext.envAt c.k g s.data) d2 96 = g 96 := by
      apply BitVec.eq_of_toNat_eq
      rw [gC_mem (q := (0, 280, 96)) rfl rfl, hb0, hwd 280 (by omega) (by omega),
        show (280 : Nat) = 272 + 8 * 1 from rfl, ← fieldOf_frame d2.dmem 272 1, hf1]
    have g97 : (gC σExt0_pushE [] pushEM (ext.envAt c.k g s.data) d2 97).toNat = j + 1 := by
      rw [gC_mem (q := (0, 288, 97)) rfl rfl, hb0, hwd 288 (by omega) (by omega),
        show (288 : Nat) = 272 + 8 * 2 from rfl, ← fieldOf_frame d2.dmem 272 2, hf2]
    have hG3 := GCore.congr (g' := gC σExt0_pushE [] pushEM (ext.envAt c.k g s.data) d2)
      (fun i h1 h2 ↦ henv' i (by omega) (by omega) (by omega))
      (fun i h1 h2 ↦ henv' i (by omega) (by omega) (by omega)) hG2
    have hNS2 : NameStr d2.dmem (g 89).toNat (g 90).toNat (g 91).toNat
        names[(c.A.streams[k]!).1]! :=
      hNS.frame fun t ht ↦ by
        have hcap0 : (g 89).toNat ≠ 0 := by have := hNS.1; omega
        exact hVag (BitVec.ofNat 64 (g 90).toNat, 1 * (g 89).toNat)
          (by rw [hVd]; unfold vecBlock; simp [hcap0]) t (by have := hNS.1; omega)
    have e : ∀ i, i ≠ 95 → i ≠ 96 → i ≠ 97 →
        gC σExt0_pushE [] pushEM (ext.envAt c.k g s.data) d2 i = g i := henv'
    refine ⟨o, names, prog, byPc, w, k, ke, kv + len, j,
      es ++ [(c.ct.values.drop kv |>.take len).map eOf], by rw [← hlens']; exact hLE, hjn, hkvl,
      ?_, ?_, g97, ⟨⟨hk, ?_, ?_⟩, hidx, hle, by rw [List.length_append, List.length_singleton, hes],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcapS, ?_, ?_⟩⟩
    · rw [e 41 (by decide) (by decide) (by decide)]; exact h41
    · rw [e 40 (by decide) (by decide) (by decide)]; exact h40
    · rw [e 84 (by decide) (by decide) (by decide)]; exact h84
    · rw [e 85 (by decide) (by decide) (by decide)]; exact h85
    · rw [e 87 (by decide) (by decide) (by decide)]; exact h87
    · rw [e 92 (by decide) (by decide) (by decide)]; exact h92
    · rw [e 39 (by decide) (by decide) (by decide)]; exact h39
    · rw [e 38 (by decide) (by decide) (by decide)]; exact h38
    · rw [e 89 (by decide) (by decide) (by decide), e 90 (by decide) (by decide) (by decide),
        e 91 (by decide) (by decide) (by decide)]
      exact hNS2
    · rw [g95]; exact h95
    · rw [g96]; exact h96
    · rw [g96]; exact h96a
    · rw [g95, g96]; exact hbody2
    · rw [e 89 (by decide) (by decide) (by decide), e 90 (by decide) (by decide) (by decide),
        g95, g96, g97, hI3, hBfv]
      exact hG3

end

end

end ProverX64V3Clmul.Shim.StartK
