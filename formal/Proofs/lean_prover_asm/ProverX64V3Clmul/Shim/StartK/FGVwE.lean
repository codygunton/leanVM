module

public import ProverX64V3Clmul.Shim.StartK.FGEntry

/-!
# `start`'s phase G: an entry's `vec_with` (`entry5` to `vwE`, `vwE` to `dropS`)

- `ColAt.frame`, `streamVec_frame`: a stream's columns in memory that agrees on its blocks;
- `EntryCore.vwFrame`: `entry5`'s facts after a call that keeps the blocks `start` owns;
- `entry5_vwE`: the entry's `vec_with::<F192>` of its value count, the values there;
- `vwE_dropS`: its `ALLOC_FAILED`, to `dropS`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

section
variable {d d' : DataMem}

/-- `u64At` at offset `8 k`, as `fieldOf`. -/
theorem u64At_field (a : BitVec 64) (k : Nat) : u64At d a (8 * k) = fieldOf d a k := rfl

/-- **A column `Vec<F192>`** in memory that agrees on its header and its buffer. -/
theorem ColAt.frame {col : BitVec 64} {vs : List E}
    (h : ProverAsm.Model.End.Repr.ColAt d col vs) (hh : AgreeAt d d' col 24)
    (hag : fieldOf d col 0 ≠ 0 →
      AgreeAt d d' (BitVec.ofNat 64 (fieldOf d col 1)) (24 * fieldOf d col 0)) :
    ProverAsm.Model.End.Repr.ColAt d' col vs := by
  unfold ProverAsm.Model.End.Repr.ColAt at h ⊢
  refine VecIn.frame h (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hh)
    (fun hne ↦ hag hne) fun j hj he hx ↦ ?_
  obtain ⟨h0, h1, h2⟩ := hx
  exact ⟨by rw [he.u64 (by omega)]; exact h0, by rw [he.u64 (by omega)]; exact h1,
    by rw [he.u64 (by omega)]; exact h2⟩

/-- **A stream's columns** (its buffer at `p`, `cap` columns, the first `n` holding `es`) in memory
that agrees on their blocks: the same columns, their blocks read alike. -/
theorem streamVec_frame {cap : Nat} {p : BitVec 64} {es : List (List E)}
    (hbody : VecBody d 24 8 (ProverAsm.Model.End.Repr.ColAt d) cap p.toNat es)
    (hag : ∀ b ∈ innerBlocks d p 0 es.length ++ vecBlock 24 cap p.toNat, AgreeAt d d' b.1 b.2) :
    VecBody d' 24 8 (ProverAsm.Model.End.Repr.ColAt d') cap p.toNat es ∧
      innerBlocks d' p 0 es.length = innerBlocks d p 0 es.length := by
  have hbuf : cap ≠ 0 → AgreeAt d d' p (24 * cap) := fun hc ↦ by
    have := hag (p, 24 * cap) (List.mem_append_right _ (by unfold vecBlock; simp [hc]))
    exact this
  have hbuf' : cap ≠ 0 → AgreeAt d d' (BitVec.ofNat 64 p.toNat) (24 * cap) := fun hc ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hbuf hc
  refine ⟨VecBody.frame hbody hbuf' fun j hj he hx ↦ ColAt.frame hx he fun hne ↦ ?_, ?_⟩
  · have hmem : vecBlock 24 (fieldOf d (elemAddr p.toNat 24 j) 0) (fieldOf d (elemAddr p.toNat 24 j) 1) ⊆
        innerBlocks d p 0 es.length := fun b hb ↦ by
      unfold innerBlocks
      refine List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, hj, by omega⟩, ?_⟩
      unfold elemAddr at hb
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    have hb0 : (BitVec.ofNat 64 (fieldOf d (elemAddr p.toNat 24 j) 1),
        24 * fieldOf d (elemAddr p.toNat 24 j) 0) ∈
        vecBlock 24 (fieldOf d (elemAddr p.toNat 24 j) 0) (fieldOf d (elemAddr p.toNat 24 j) 1) := by
      unfold vecBlock; simp [hne]
    exact hag _ (List.mem_append_left _ (hmem hb0))
  · obtain ⟨hlen, -, -, -, -⟩ := hbody
    refine innerBlocks_congr ?_
    by_cases hc : cap = 0
    · have : es.length = 0 := by omega
      rw [this]; exact fun i hi ↦ absurd hi (by omega)
    · exact (hbuf hc).mono (by omega)

end


section
variable [Host] {c : SC}

/-- The value count `ke + j` is below `2 ^ 64`. -/
theorem ent_lt (h : SHyp c) {i : Nat} (hi : i < c.A.entries.length) : c.A.entries[i]! < 2 ^ 64 := by
  rw [← (ent_word h hi).2.1]; exact LibcWitness.wordOf_lt _ _

/-- **`entry5`'s value count**: the load from region `6`, the count `ke + j`. -/
theorem entry5_load (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtS c entry5 P g s) {todo : List HeapBlock}
    (hb : SBase c todo s.data) {ke j : Nat} (hi : ke + j < c.A.entries.length)
    (h38 : (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64)
    (h92 : (g 92).toNat = 8 * j) :
    (Sym.load 6 0 8).eval (entry5.envAt c.k g s.data) = BitVec.ofNat 64 c.A.entries[ke + j]! := by
  have h92' : g 92 = BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq; rw [h92, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ent_load h hb hi (by rw [entry5_base6 hA]; exact ent_ptr hi h38 h92')

/-- **The entry's `vec_with::<F192>`** of its value count, the values there: `vwE`. -/
theorem entry5_vwE (h : SHyp c) (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.f192VecSym 8 24 c.rt c.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c entry5 (PEntry5 c) g s) {s1 : MachineState}
    (hm : Match (entry5.envAt c.k g s.data) wEntry5.S1 s1.data)
    (hc : (SBool.cmp .ult .W64 (.var 41) (.load 6 0 8)).eval (entry5.envAt c.k g s.data) = false)
    (hpc : Stop.Ok (entry5.envAt c.k g s.data) c.k s1 (.call Callees.VecWith.f192VecSym 492)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c vwE (PVwE c) (gC σEntry51_vwE [] vwM (entry5.envAt c.k g s.data) s2.data) s2) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, j, es, hk, hidx, hle, hj, hes, hlead, hwk, h87, h92,
    h84, h85, h39, h38, hkv, h41, h40, hNS, h95, h97, h96, h96a, hcap, hbody, hG⟩ := hA.p
  have henv : (entry5.envAt c.k g s.data).vars = g := rfl
  have hi : ke + j < c.A.entries.length := by omega
  set len := c.A.entries[ke + j]! with hlend
  have hld := entry5_load h hA hG.base hi h38 h92
  have hlt64 := ent_lt h hi
  have hge : len ≤ c.A.values.length - kv := by
    have h1 := hc
    simp only [SBool.eval, CmpOp.apply, low_W64] at h1
    have h2 : ¬ (BitVec.ult (g 41) (BitVec.ofNat 64 len) = true) := fun h' ↦ by
      have h3 : BitVec.ult ((Sym.var 41).eval (entry5.envAt c.k g s.data))
          ((Sym.load 6 0 8).eval (entry5.envAt c.k g s.data)) = true := by rw [hld]; exact h'
      rw [h3] at h1; cases h1
    simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt, BitVec.toNat_ofNat] at h2
    rw [Nat.mod_eq_of_lt hlt64] at h2
    rw [← h41]; exact h2
  have hlens := lensOf_cons (c := c) hj hle
  have hLE : LE c o names prog byPc w k ke es (len :: lensOf c k ke (j + 1)) kv := by
    refine ⟨hwk, ?_⟩
    rw [← hlens]
    exact hlead
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0⟩ := ckEntry51_vwE
  have hw : writesWithin wEntry5.S1 _ = true := callOk2_ww hok
  have hrsi : reg s1.data .rsi = BitVec.ofNat 64 len := (hm.regs .rsi _ hrsi0).trans hld
  have hb0 : (entry5.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have h92' : g 92 = BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq; rw [h92, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine vw_call h (by decide) hvw rfl rfl rfl hA hG.base (fun r b n h6 hr t ht ↦ ?_) hm hpc hw hlim
    hrsp0 hrdi0 rfl (resM := vwM) hok (by decide) rfl rfl hcv fun d2 new hb2 hfr hblk _ hout ↦ ?_
  · -- Region `6`: the value count, input bytes.
    have hr7 : r < 7 := by
      by_contra hc'
      rw [show (entry5.envAt c.k g s.data).regions = entry5.regions g from rfl, Cut.regions_get,
        List.getElem?_eq_none (by simp [entry5, mk, baseRs]; omega)] at hr
      cases hr
    have hr6 : r = 6 := by omega
    subst hr6
    have e6 : (entry5.envAt c.k g s.data).regions[6]? = some (g 94, 8) := rfl
    rw [e6] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    have hb94 : g 94 = BitVec.ofNat 64 (c.pE + 8 * (ke + j)) := by
      rw [← (Env.base_eq (n := 8) e6 : (entry5.envAt c.k g s.data).base 6 = g 94), entry5_base6 hA]
      exact ent_ptr hi h38 h92'
    rw [hb94]
    exact held_R h ((ent_word h hi).1 t ht).1 ((ent_word h hi).1 t ht).2
  · ------------------------------------------------------------------ `vwE`'s facts
    set G := gC σEntry51_vwE [] vwM (entry5.envAt c.k g s.data) d2 with hGd
    have hsv : ∀ i, i ≠ 69 → i ≠ 70 → i ≠ 71 → i ≠ 98 → i ≠ 41 → G i = g i :=
      fun i a1 a2 a3 a4 a5 ↦ by
        rw [hGd, gC_sv rfl (by simp [vwM, a1.symm, a2.symm, a3.symm])]
        unfold sv σEntry51_vwE
        by_cases e87 : i = 87
        · subst e87; rfl
        by_cases e92 : i = 92
        · subst e92; rfl
        by_cases e40 : i = 40
        · subst e40; rfl
        rw [lookup_none (by simp; omega)]
        rfl
    have hmem : ∀ i o, (0, o, i) ∈ vwM → G i = word d2.dmem (c.base + BitVec.ofNat 64 o) :=
      fun i o hi' ↦ by
        simp only [vwM, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hi'
        rcases hi' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rw [hGd, gC_mem rfl rfl, hb0]
    have h8 : c.base + BitVec.ofNat 64 24 + 8#64 = c.base + BitVec.ofNat 64 32 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Model.End.Repr.addr_add]
    have h16 : c.base + BitVec.ofNat 64 24 + 16#64 = c.base + BitVec.ofNat 64 40 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Model.End.Repr.addr_add]
    have g69 := hmem 69 24 (by simp [vwM])
    have g70 : G 70 = word d2.dmem (c.base + BitVec.ofNat 64 24 + 8#64) := by
      rw [h8]; exact hmem 70 32 (by simp [vwM])
    have g71 : G 71 = word d2.dmem (c.base + BitVec.ofNat 64 24 + 16#64) := by
      rw [h16]; exact hmem 71 40 (by simp [vwM])
    have g98 : (G 98).toNat = len := by
      rw [hGd, gC_sv rfl (by simp [vwM])]
      show ((Sym.load 6 0 8).eval (entry5.envAt c.k g s.data)).toNat = _
      rw [hld, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have g41 : (G 41).toNat = c.A.values.length - (kv + len) := by
      rw [hGd, gC_sv rfl (by simp [vwM])]
      show (BinOp.apply .sub .W64 (g 41) ((Sym.load 6 0 8).eval (entry5.envAt c.k g s.data))).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hld, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, h41]; exact hge),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, h41]
      omega
    -- The blocks `start` owns, kept.
    have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := fun i hi' ↦ by
      show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact vw_frame_keep h rfl hA.fixed (by decide) hfr (by simp only [slot]; omega)
        (by simp only [slot]; omega) (by
          intro q hq
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl <;> simp only [slot] <;> omega)
    set X := nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat with hXd
    set V := vecBlock 1 (g 89).toNat (g 90).toNat with hVd
    set I := innerBlocks s.data.dmem (g 96) 0 j with hId
    set Bf := vecBlock 24 (g 95).toNat (g 96).toNat with hBfd
    have hagM : ∀ b ∈ V ++ I ++ Bf, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb i hi' ↦
      hblk b (List.mem_append_right _ hb) i hi'
    obtain ⟨hbody2, hI2⟩ := streamVec_frame (d' := d2.dmem) (p := g 96) hbody
      (fun b hb i hi' ↦ by
        refine hagM b ?_ i hi'
        rw [hes] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact List.mem_append_left _ (List.mem_append_right _ hb)
        · exact List.mem_append_right _ hb)
    have hNS2 : NameStr d2.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! :=
      hNS.frame fun t ht ↦ by
        have hcap0 : (g 89).toNat ≠ 0 := by have := hNS.1; omega
        exact hagM (BitVec.ofNat 64 (g 90).toNat, 1 * (g 89).toNat)
          (List.mem_append_left _ (List.mem_append_left _ (by rw [hVd]; unfold vecBlock; simp [hcap0])))
          t (by have := hNS.1; omega)
    have hcore : ∀ more, SBase c (X ++ (V ++ I ++ Bf) ++ more) d2 →
        EntryCore c G d2 names prog byPc w k ke j es more := fun more hb' ↦ by
      have hG2 := (GCore.frame hG (fun b hb i hi' ↦ hblk b (List.mem_append_left _ hb) i hi') hhdr
        (by rw [← List.append_assoc]; exact hb')).1
      have hG3 := GCore.congr (g' := G)
        (fun i h1 h2 ↦ hsv i (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun i h1 h2 ↦ hsv i (by omega) (by omega) (by omega) (by omega) (by omega)) hG2
      have e : ∀ i, i = 84 ∨ i = 85 ∨ i = 87 ∨ i = 92 ∨ i = 39 ∨ i = 38 ∨ i = 89 ∨ i = 90 ∨
          i = 91 ∨ i = 95 ∨ i = 96 ∨ i = 97 → G i = g i := fun i hi' ↦
        hsv i (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨⟨hk, ?_, ?_⟩, hidx, hle, hes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap, ?_, ?_⟩
      · rw [e 84 (by omega)]; exact h84
      · rw [e 85 (by omega)]; exact h85
      · rw [e 87 (by omega)]; exact h87
      · rw [e 92 (by omega)]; exact h92
      · rw [e 39 (by omega)]; exact h39
      · rw [e 38 (by omega)]; exact h38
      · rw [e 89 (by omega), e 90 (by omega), e 91 (by omega)]; exact hNS2
      · rw [e 95 (by omega)]; exact h95
      · rw [e 96 (by omega)]; exact h96
      · rw [e 96 (by omega)]; exact h96a
      · rw [e 95 (by omega), e 96 (by omega)]; exact hbody2
      · rw [e 89 (by omega), e 90 (by omega), e 95 (by omega), e 96 (by omega), e 97 (by omega),
          h97, ← hes, hI2, hes]
        exact hG3
    rw [hrsi] at hout
    have hlen' : (BitVec.ofNat 64 len).toNat = len := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    refine ⟨o, names, prog, byPc, w, k, ke, kv, j, len, lensOf c k ke (j + 1), es, hLE, hlens, g98,
      by omega, g41, ?_, ?_, ?_⟩
    · rw [hsv 40 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h40
    · rw [hsv 97 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h97
    · rcases vwOut8 hout with ⟨hw0, hby, rfl, hrf⟩ | ⟨hw0, hw16, hq0, hq8, hcap', rfl⟩
      · exact .inl ⟨⟨by rw [g69, hw0], hby, hrf (by rw [hlen']; have := (area_ok h (j := 7) (by decide)).1; change c.A.values.length < _ at this; omega)⟩, hcore [] (by simpa only [List.append_assoc] using hb2)⟩
      · refine .inr ⟨⟨by rw [g69, hw0, hlen'], by rw [g71, hw16], by rw [g70]; exact hq0,
          by rw [g70]; exact hq8, by rw [hlen'] at hcap'; omega⟩, hcore _ ?_⟩
        rw [g69, g70, hw0]
        simpa only [List.append_assoc] using hb2

end


section
variable [Host] {c : SC}

/-- **The entry's `vec_with`'s `ALLOC_FAILED`**: to `dropS`. -/
theorem vwE_dropS (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vwE (PVwE c) g s) {s1 : MachineState}
    (hm : Match (vwE.envAt c.k g s.data) wVwE.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vwE.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + dropS.i)) :
    AtS c dropS (PDropS c) (gOf σVwE0_dropS (vwE.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, j, len, lens, es, hLE, hlens, h98, hkvl, h41, h40, h97,
    hbr⟩ := hA.p
  have henv : (vwE.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 = BitVec.ofNat 64 18446744073709551615 := cond_eqT hc
  obtain ⟨⟨-, hby, hrf⟩, hE⟩ : AllocFailedAt c g s.data 69 ∧
      EntryCore c g s.data names prog byPc w k ke j es [] := by
    rcases hbr with hr | ⟨⟨hn, -, -, -, hcap⟩, -⟩
    · exact hr
    · have hx : (g 69).toNat = 18446744073709551615 := by rw [h69, BitVec.toNat_ofNat]
      rw [hx] at hn
      rw [← hn] at hcap
      exact absurd hcap (by decide)
  obtain ⟨-, -, hle, hes, -, -, -, -, hNS, h95, -, -, -, hbody, hG⟩ := hE
  have hfail : Leads (start c.hd c.ct) (o ++ [false]) (fail allocFailed) :=
    hLE.2.trans fun r ↦ Leads.bind_error (entriesAt_fail (by
      show len ≤ (c.ct.values.drop kv).length
      rw [List.length_drop]
      show len ≤ (c.A.values.map limbWords).length - kv
      rw [List.length_map]; omega)) r
  have h70 : (g 70).toNat = ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 :=
    (frame_word (A := vwE) rfl hA (X := 24) (j := 70) (by decide)).symm
  have hst : ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 % 2 ^ 32 = 4 := by
    refine status_alloc ?_
    rw [show c.base + BitVec.ofNat 64 32 = c.base + BitVec.ofNat 64 24 + 8#64 by
      simp only [ProverAsm.Model.End.Repr.addr_add]]
    exact hby
  obtain ⟨hok, hlim, hcv⟩ := ckVwE0_dropS
  refine edge_step h rfl hA hG.base hm hpc (B := dropS) (P' := PDropS c) (σs := σVwE0_dropS)
    (p := 6) (lim := []) hok hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  have hdm := dmem_nil hsame
  have hk' : ∀ i, i ≠ 29 → gOf σVwE0_dropS (vwE.envAt c.k g s.data) i = g i := fun i hi ↦
    gOf_off henv fun q hq ↦ by
      simp only [σVwE0_dropS, List.mem_singleton] at hq; subst hq; exact hi
  have hG' := GCore.congr (g' := gOf σVwE0_dropS (vwE.envAt c.k g s.data))
    (fun i h1 h2 ↦ hk' i (by omega)) (fun i h1 h2 ↦ hk' i (by omega)) (hG.of_dmem hdm hb1)
  unfold PDropS
  rw [hk' 89 (by decide), hk' 90 (by decide), hk' 95 (by decide), hk' 96 (by decide),
    hk' 97 (by decide)]
  refine ⟨⟨o ++ [false], allocFailed, w, ⟨hfail, fun _ ↦ hrf⟩, ?_, by decide, ?_, ?_, hG'.wit⟩, fun h0 ↦ ?_, ?_⟩
  · rw [gOf_some rfl]
    show (Sym.bytesOf (g 70) 0 4).toNat = _
    rw [bytesOf04, h70, hst]
    rfl
  · have e : innerBlocks s1.data.dmem (g 96) 0 (g 97).toNat =
        innerBlocks s.data.dmem (g 96) 0 (g 97).toNat := by rw [hdm]
    rw [e, ← List.append_assoc (vecBlock 1 (g 89).toNat (g 90).toNat)]
    simpa only [List.append_nil] using hG'.base
  · exact hG'.map.tableOk
  · have := hNS.2.2.2.1; omega
  · rw [h97, ← hes]; exact hbody.1

end

end

end ProverX64V3Clmul.Shim.StartK
