module

public import ProverX64V3Clmul.Shim.StartK.DecodeHint
public import ProverX64V3Clmul.Shim.StartK.FGStreams
public import ProverX64V3Clmul.Shim.StartK.FGCall
public import ProverX64V3Clmul.Shim.StartK.FGVwOp

/-!
# `start`'s phase G: the name's `String` (`name5` to `so`)

`string_of(16(%rsp), name.ptr, name.len)` on the `k`th record's name, the `&str` read from the
names' buffer (region `7`): `ALLOC_FAILED`, or the name's `String`, its buffer a new block.

- `wordOf8_mod32`: a word's low half;
- `gC_field`: a call's result word in the frame, as `fieldOf`;
- `R_not_lim`: an input byte is off a call leaf's writes;
- `name5_so`: the call, at `StringOfSpec`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- A word's low half: its low four bytes. -/
theorem wordOf8_mod32 (d : DataMem) (a : BitVec 64) :
    ProverAsm.Runtime.wordOf d a 8 % 2 ^ 32 = ProverAsm.Runtime.wordOf d a 4 := by
  unfold ProverAsm.Runtime.wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  have b1 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 1)).getD 0)
  have b2 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 2)).getD 0)
  have b3 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 3)).getD 0)
  have b4 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 4)).getD 0)
  have b5 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 5)).getD 0)
  have b6 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 6)).getD 0)
  have b7 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 7)).getD 0)
  simp only [Nat.reducePow] at b0 b1 b2 b3 b4 b5 b6 b7 ⊢
  omega

section
variable [Host] {c : SC}

/-- **A call's result word in the frame** at `X`, as `fieldOf` of the memory after it. -/
theorem gC_field (h : SHyp c) {σs : List (Nat × Sym)} {resM : List (Nat × Nat × Nat)} {env : Env}
    (hb0 : env.base 0 = c.base) {d2 : MachineData} (hkd : KeptRel (rtRel c.σ₀.own) c.m0.dmem d2.dmem) {X j : Nat}
    (hq : resM.find? (fun q ↦ q.2.2 == j) = some (0, X, j)) (hX : X + 8 ≤ fsz + 8) :
    (gC σs [] resM env d2 j).toNat = fieldOf d2.dmem (c.base + BitVec.ofNat 64 X) 0 := by
  rw [gC_mem (q := (0, X, j)) rfl hq]
  dsimp only
  rw [hb0]
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact word_toNat' fun i hi ↦ by
    rw [ProverAsm.Model.End.Repr.addr_add]; exact held_kept hkd (held_frame h (by omega))

/-- **An input byte is off a leaf's writes** in the frame. -/
theorem R_not_lim (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) (h0 : ∀ q ∈ lim, q.1 = 0) {a : BitVec 64} (hr : c.R a) :
    ¬ InLim (A.env g d ret) lim a := fun hl ↦
  (h.areas a hr).2.1 (frame_scratch h (inLim0_frame hrs hfx hlim h0 h hl))

/-- An input byte that was data memory at the entry is held. -/
theorem held_R (h : SHyp c) {a : BitVec 64} (hr : c.R a) (hm : (c.m0.dmem.get? a).isSome) :
    c.Held a := by
  obtain ⟨ho, hs, -⟩ := h.areas _ hr
  exact held_of h hm ho hs fun hsm ↦ (h.sm _ hsm).2.2.2.2.1 hr

/-- `string_of`'s results' words: the `String` at `16(%rsp)` (ghosts `89` to `91`). -/
def soM : List (Nat × Nat × Nat) := [(0, 24, 89), (0, 32, 90), (0, 40, 91)]

/-- The blocks `string_of` hands out, read off its result at `16(%rsp)`. -/
def soNew (c : SC) (m' : MachineData) : List HeapBlock :=
  if fieldOf m'.dmem (c.base + BitVec.ofNat 64 24) 0 = 2 ^ 64 - 1 then []
  else vecBlock 1 (fieldOf m'.dmem (c.base + BitVec.ofNat 64 24) 0)
    (fieldOf m'.dmem (c.base + BitVec.ofNat 64 24) 1)

/-- `name5`'s region `6`: the record at ghost `84`; region `7`: the name's `&str`. -/
theorem name5_bases {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c name5 P g s) :
    (name5.envAt c.k g s.data).base 6 = g 84 ∧
      (name5.envAt c.k g s.data).base 7 =
        BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64 (g 86) (BitVec.ofNat 64 4)) := by
  have h6 := hA.m.aliases (.var 84) 6 0 (by decide)
  have h7 := hA.m.aliases (.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 86) (.lit 4))) 7 0
    (by decide)
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h6 h7
  exact ⟨h6.symm, h7.symm⟩

/-- **`string_of`** on the `k`th record's name: `so`. -/
theorem name5_so (h : SHyp c) (hso : StringOfSpec c.rt c.S) {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c name5 (PName5 c) g s) {s1 : MachineState}
    (hm : Match (name5.envAt c.k g s.data) wName5.S0 s1.data)
    (hpc : Stop.Ok (name5.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.entryLabel 456)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c so (PSo c) (gC σName50_so [] soM (name5.envAt c.k g s.data) s2.data) s2) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, h84, h85⟩, hL, h86, hidx, hG⟩ := hA.p
  have henv : (name5.envAt c.k g s.data).vars = g := rfl
  have hrs : name5.rs.take 6 = baseRs := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  obtain ⟨hb6, hb7⟩ := name5_bases hA
  have hb6' : (name5.envAt c.k g s.data).base 6 = BitVec.ofNat 64 (c.pS + 16 * k) := hb6.trans h84
  -- The name's index and its `&str`.
  obtain ⟨h32, h30, hle, hcap, hNA, hNR, hNB⟩ := hG.names
  have hlt64 : (c.A.streams[k]!).1 < 2 ^ 64 := by omega
  have g86 : g 86 = BitVec.ofNat 64 (c.A.streams[k]!).1 := by
    apply BitVec.eq_of_toNat_eq; rw [h86, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have h16 : 16 * (c.A.streams[k]!).1 < 2 ^ 64 := by omega
  have hb7' : (name5.envAt c.k g s.data).base 7 = g 31 + BitVec.ofNat 64 (16 * (c.A.streams[k]!).1) := by
    rw [hb7, g86, shl4_ofNat h16]
    simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨hsize, hbytes, hnwN⟩ := hNA (c.A.streams[k]!).1 hidx
  set p := fieldOf s.data.dmem (g 31 + BitVec.ofNat 64 (16 * (c.A.streams[k]!).1)) 0 with hpd
  set bs := names[(c.A.streams[k]!).1].toUTF8.toList with hbsd
  have hbsl : bs.length = names[(c.A.streams[k]!).1].toUTF8.size := by rw [hbsd, ByteArray.length_toList]
  have hname : names[(c.A.streams[k]!).1]! = names[(c.A.streams[k]!).1] := getElem!_pos names (c.A.streams[k]!).1 hidx
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0, hrdx0⟩ := ckName50_so
  have hw := callOk2_ww hok
  have hclim : limOk name5 [(0, 24, 48)] = true := by decide +kernel
  have hfr0 : (name5.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 rfl hA.fixed s.data _
  have hb0 : (name5.envAt c.k g s.data).base 0 = c.base := Env.base_eq hfr0
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 := leaf_ptr0 rfl hA.fixed hm hrdi0
  have hrsi : reg s1.data .rsi = BitVec.ofNat 64 p := by
    refine (hm.regs .rsi _ hrsi0).trans ?_
    simp only [Sym.eval]
    rw [load8, hb7']
    unfold fieldOf at hpd
    rw [hpd, Nat.mul_zero]
    rfl
  have hrdx : (reg s1.data .rdx).toNat = names[(c.A.streams[k]!).1].toUTF8.size := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ hrdx0]
    simp only [Sym.eval]
    rw [load8, hb7', BitVec.toNat_ofNat, show (name5.envAt c.k g s.data).mem0 = s.data.dmem from rfl]
    have e : wordOf s.data.dmem (g 31 + BitVec.ofNat 64 (16 * (c.A.streams[k]!).1) + BitVec.ofNat 64 8) 8 =
        fieldOf s.data.dmem (g 31 + BitVec.ofNat 64 (16 * (c.A.streams[k]!).1)) 1 := rfl
    rw [e, hsize]
    exact Nat.mod_eq_of_lt (by rw [← hsize]; exact LibcWitness.wordOf_lt _ _)
  -- The name's bytes: the input's, held, off the leaf's writes.
  have hNRi : ∀ t < bs.length, c.R (BitVec.ofNat 64 p + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 p + BitVec.ofNat 64 t)).isSome := fun t ht ↦
    hNR (c.A.streams[k]!).1 hidx t (by rw [hbsl] at ht; exact ht)
  -- The names' buffer, a block `start` owns.
  have hg30 : (g 30).toNat ≠ 0 := by omega
  have hblk : (g 31, 16 * (g 30).toNat) ∈ nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ [] := by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    unfold nameOpBlocks vecBlock
    simp [hg30]
  have hnwB : NoWrap (g 31) (16 * (g 30).toNat) := by
    obtain ⟨-, ⟨σ, hn, ht, -⟩, -⟩ := hG.base
    exact (hn.2.1.2.2 _ (ht.2 _ hblk).1).2.1
  refine plain_callT h hrs rfl hA hG.base (fun r b n h6 hr i hi ↦ ?_) hm hpc hw hlim hrsp0
    (fun σ ↦ hso σ bs) rfl (res := []) (resM := soM) hok (by decide) rfl rfl hcv hclim (by decide)
    (T := fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ _ h ↦ h) (soNew c)
    (fun σ hn ht hpre hdf hk hrsp hsame hag ↦ ?_) fun σ d2 hb1 hn1 hsame hb2 hfr hblk' _ hq ↦ ?_
  · ------------------------------------------------------------------ `name5`'s regions
    have hr8 : r < 8 := by
      by_contra hc
      rw [show (name5.envAt c.k g s.data).regions = name5.regions g from rfl, Cut.regions_get,
        List.getElem?_eq_none (by simp [name5, mk, baseRs]; omega)] at hr
      cases hr
    have hr67 : r = 6 ∨ r = 7 := by omega
    rcases hr67 with rfl | rfl
    · have e6 : (name5.envAt c.k g s.data).regions[6]? = some (g 84, 16) := rfl
      rw [e6] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      rw [h84]
      exact .inl (held_R h (srec_byte h hk hi).1 (srec_byte h hk hi).2)
    · have e7 : (name5.envAt c.k g s.data).regions[7]? = some (g 88, 16) := rfl
      rw [e7] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      have hb88 : g 88 = g 31 + BitVec.ofNat 64 (16 * (c.A.streams[k]!).1) := by
        rw [← hb7']; exact (Env.base_eq (n := 16) e7).symm
      refine .inr ⟨_, hblk, ?_⟩
      rw [hb88, ProverAsm.Model.End.Repr.addr_add]
      exact ProverX64V3Clmul.Shim.inRange_of hnwB (by omega)
  · ------------------------------------------------------------------ the precondition, the post
    obtain ⟨hmV, hnwV, hapV, hnoV, hgV⟩ :=
      obj_frame h hn hk hrsp (o := 24) (n := 24) (by decide) (by decide) (by decide)
    have hsameR : ∀ t < bs.length, s1.data.dmem.get? (BitVec.ofNat 64 p + BitVec.ofNat 64 t) =
        s.data.dmem.get? (BitVec.ofNat 64 p + BitVec.ofNat 64 t) := fun t ht ↦
      hsame _ (R_not_lim h hrs hA.fixed hlim (by decide) (hNRi t ht).1)
    refine ⟨⟨⟨hdf, hpre, fun q hq ↦ ?_, ?_⟩, ?_, ?_, ?_, fun t ht ↦ ?_⟩, ?_⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      subst hq
      rw [hrdi]
      exact ⟨hmV, hnwV, hapV, hnoV, hgV⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil]
      exact List.pairwise_singleton _ _
    · rw [hrsi]
      intro t ht
      rw [hsameR t ht]
      exact hbytes t ht
    · rw [hrdx, hbsl]
    · rw [hrsi, hbsl]; exact hnwN
    · rw [hrsi]
      have hH := held_R h (hNRi t ht).1 (hNRi t ht).2
      refine ⟨fun hown ↦ hH.not_fresh (hn.2.2.2 _ hown), fun hs ↦ ?_⟩
      exact (h.areas _ (hNRi t ht).1).2.1 (scratchRet_stack h hrsp hs)
    · rintro m' ⟨hdf', hH, σ', hrp, hng, hres⟩
      rw [hrdi] at hres
      refine ⟨hdf', hH, σ', _, hrp, fun a ha ↦ .inl ?_, hng, ?_⟩
      · refine ⟨(0, 24, 48), by simp, c.base, fsz + 8, hfr0, ?_⟩
        have hx : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 :=
          toNat_add_ofNat _ _ (by omega)
        rw [hrdi, inRange_iff (by omega), hx] at ha
        exact ⟨by simp only; omega, by simp only; omega⟩
      · unfold soNew
        rcases hres with ⟨f0, -, hlv, -⟩ | ⟨f0, -, ⟨hn0, -, hlv⟩ | ⟨hn0, hq0, hn63, hhand, -, hlv⟩⟩
        · rw [ite_eq_left f0, hlv]
          exact ⟨rfl, List.nodup_nil, fun _ hb ↦ (List.not_mem_nil hb).elim⟩
        · rw [ite_eq_right (by rw [f0]; omega), f0, hn0]
          exact ⟨by rw [hlv]; rfl, List.nodup_nil, fun _ hb ↦ (List.not_mem_nil hb).elim⟩
        · rw [ite_eq_right (by rw [f0]; omega), f0]
          unfold vecBlock
          rw [ite_eq_right hn0, Nat.one_mul]
          refine ⟨by rw [hlv]; rfl, List.nodup_singleton _, fun b hb ↦ ?_⟩
          rw [List.mem_singleton] at hb
          subst hb
          refine ⟨Nat.pos_of_ne_zero hn0, fun i hi ↦ ?_⟩
          rcases (hhand.2.2 i hi).1 with h' | h' | h'
          · exact .inl h'
          · exact .inr h'
          · exact h'.elim
  · ------------------------------------------------------------------ `so`'s facts
    obtain ⟨hdf', hH, σ', hrp, hng, hres⟩ := hq
    rw [hrdi] at hres
    have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hkd : KeptRel (rtRel c.σ₀.own) c.m0.dmem d2.dmem := hk1.trans_rt hrp.keep (fun _ h ↦ h) hn1.2.2.2
    have gk : ∀ j, j ≠ 87 → j ≠ 89 → j ≠ 90 → j ≠ 91 → (gC σName50_so [] soM (name5.envAt c.k g s.data) d2) j = g j := fun j a1 a2 a3 a4 ↦ by
      rw [gC_sv rfl (by simp [soM, a2.symm, a3.symm, a4.symm])]
      exact gOf_off henv fun q hq ↦ by
        simp only [σName50_so, List.mem_singleton] at hq; subst hq; exact a1
    have g87 : (gC σName50_so [] soM (name5.envAt c.k g s.data) d2) 87 = BitVec.ofNat 64 (c.A.streams[k]!).2 := by
      rw [gC_sv rfl (by simp [soM])]
      show (Sym.load 6 8 8).eval (name5.envAt c.k g s.data) = _
      have := srec_load h hG.base hk hb6' (t := 1) (by decide)
      simpa using this
    have g89 : ((gC σName50_so [] soM (name5.envAt c.k g s.data) d2) 89).toNat = fieldOf d2.dmem (c.base + BitVec.ofNat 64 24) 0 :=
      gC_field h hb0 hkd (X := 24) rfl (by omega)
    have g90 : ((gC σName50_so [] soM (name5.envAt c.k g s.data) d2) 90).toNat = fieldOf d2.dmem (c.base + BitVec.ofNat 64 24) 1 := by
      rw [fieldOf_frame]; exact gC_field h hb0 hkd (X := 32) rfl (by omega)
    have g91 : ((gC σName50_so [] soM (name5.envAt c.k g s.data) d2) 91).toNat = fieldOf d2.dmem (c.base + BitVec.ofNat 64 24) 2 := by
      rw [fieldOf_frame]; exact gC_field h hb0 hkd (X := 40) rfl (by omega)
    -- Phase G's facts after the call.
    have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := mapA_agree fun o' h48 ho hout ↦
      hfr _ (inFrame_of h (o := o') (n := 1) (by decide) (by omega) (by
          show (c.base + BitVec.ofNat 64 o' - (c.base + BitVec.ofNat 64 o')).toNat < 1
          simp))
        (frame_not_lim h hrs hA.fixed (by decide) (by omega) fun q hq ↦ by
          simp only [List.mem_singleton] at hq; subst hq; simp only; omega)
        (frame_not_lim h hrs hA.fixed (by decide) (by omega) hout)
    have hcore : ∀ more', SBase c (nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more') d2 →
        GCore c (gC σName50_so [] soM (name5.envAt c.k g s.data) d2) d2 names prog byPc w more' := fun more' hb' ↦
      GCore.congr (fun j h1 h2 ↦ gk j (by omega) (by omega) (by omega) (by omega))
        (fun j h1 h2 ↦ gk j (by omega) (by omega) (by omega) (by omega))
        (GCore.frame hG (fun b hb i hi ↦ hblk' b (by simpa only [List.append_nil] using hb) i hi id)
          hhdr hb').1
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hL
    refine ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, ?_, ?_⟩, ⟨l1, l2, ?_, ?_, ?_, ?_⟩, hidx,
      ?_, ?_⟩
    · rw [gk 84 (by decide) (by decide) (by decide) (by decide)]; exact h84
    · rw [gk 85 (by decide) (by decide) (by decide) (by decide)]; exact h85
    · rw [gk 39 (by decide) (by decide) (by decide) (by decide)]; exact l3
    · rw [gk 38 (by decide) (by decide) (by decide) (by decide)]; exact l4
    · rw [gk 41 (by decide) (by decide) (by decide) (by decide)]; exact l5
    · rw [gk 40 (by decide) (by decide) (by decide) (by decide)]; exact l6
    · rw [g87, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have := (srec_word h hk (t := 1) (by decide)).2.1
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at this
      rw [← this]; exact LibcWitness.wordOf_lt _ _
    · rcases hres with ⟨f0, f8, hlv, hrf⟩ | ⟨f0, f2, hcase⟩
      · refine .inl ⟨by rw [g89, f0], ?_, hrf (by rw [hbsl]; exact hNB _ (List.getElem_mem hidx)), hcore [] ?_⟩
        · rw [g90]
          unfold fieldOf
          rw [wordOf8_mod32]
          exact f8
        · have e : soNew c d2 = [] := by unfold soNew; rw [ite_eq_left f0]
          simpa only [List.append_nil, e] using hb2
      · have hn63 : bs.length < 2 ^ 63 := by
          rcases hcase with ⟨hn0, -⟩ | ⟨-, -, hn63, -⟩
          · rw [hn0]; decide
          · exact hn63
        have e : soNew c d2 = vecBlock 1 ((gC σName50_so [] soM (name5.envAt c.k g s.data) d2) 89).toNat ((gC σName50_so [] soM (name5.envAt c.k g s.data) d2) 90).toNat := by
          unfold soNew; rw [ite_eq_right (by rw [f0]; omega), g89, g90]
        refine .inr ⟨⟨by rw [g89, f0, hbsl, hname], by rw [g91, f2, hbsl, hname],
          by rw [hname, ← hbsl]; exact hn63, ?_, ?_⟩,
          hcore _ (by rw [← e]; simpa only [List.append_nil] using hb2)⟩
        · rcases hcase with ⟨-, hq1, -⟩ | ⟨-, hq0, -⟩
          · rw [g90, hq1]; decide
          · intro h0
            exact hq0 (by rw [← g90, h0]; rfl)
        · rw [hname, g90]
          rcases hcase with ⟨hn0, -⟩ | ⟨-, -, -, -, hby, -⟩
          · exact fun t ht ↦ absurd ht (by
              rw [show names[(c.A.streams[k]!).1].toUTF8.toList = bs from rfl, hn0]; exact Nat.not_lt_zero _)
          · exact hby

end

end

end ProverX64V3Clmul.Shim.StartK
