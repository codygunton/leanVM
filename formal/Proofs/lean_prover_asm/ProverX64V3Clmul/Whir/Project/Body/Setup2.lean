module

public import ProverX64V3Clmul.Whir.Project.Body.Setup

/-!
# The closure of `Terms::project`: the setup's other blocks

`setup_d`: the sums are cleared and the pending dots asked for; `setup_f`, `setup_m` the same for the pending fold and its mass; `setup_end`: to the sweeps. `setup : Setup`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {new : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {st : MachineState} {l : List ((BitVec 64 × Nat) × (DataMem → Prop))}

/-- **The pending dots' block**: the sums are cleared, then it is asked for. -/
theorem setup_d (T : Tk x k kf ka kd y t o) {N : Nat} (hbl : (b.s, 24 * 64) ∈ new) (hne : ∀ q ∈ l, q.1 ≠ (b.s, 24 * 64)) (hs : b.s ≠ 0)
    (h : HAt x k c191 new (fun g d ↦ Gh y t o b g ∧ Body.Facts new l d.dmem) g st)
    (hnext : ∀ p g' st', HAt x k c217 ((p, 32 * y.P) :: new) (fun g d ↦ Gh y t o { b with d := p } g ∧ Body.Facts ((p, 32 * y.P) :: new) (((b.s, 24 * 64), Zf b.s 24 3 64) :: l) d.dmem) g' st' → p ≠ 0 →
      x.c.Go N ((p, 32 * y.P) :: new ++ x.old) st') : x.c.Go (N + 1) (new ++ x.old) st := by
  have n := T.nums
  have h2 := n.P0
  have h3 : y.P ≤ nB y * y.P := Nat.le_mul_of_pos_left _ (by have := n.lohi; have := n.hiB; omega)
  have h4 := n.PB
  have hx := T.ok
  have hroom := T.room
  have hnw : NoWrap b.s (24 * 64) := h.hp.noWrap hbl
  refine go_call (h.walk T.ok T.pc W191 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩)
  · exact absurd ((h.p.1 71 (by decide) (by decide)).symm.trans (nullT hl.2.1.1)) hs
  have h198 := h.to (P' := fun g d ↦ Gh y t o b g ∧ g 71 = b.s ∧ g 110 = b.s + BitVec.ofNat 64 (24 * (64 - 1)) ∧ Body.Facts new l d.dmem) T.ok
    (T.good63 (p := b.s) hbl (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) T.F hl e191 fun _ hsm ↦
      ⟨h.p.1.loop rfl rfl, h.p.1 71 (by decide) (by decide), by show BinOp.apply .add .W64 (g 71) _ = _; rw [ChunkWalk.add64, h.p.1 71 (by decide) (by decide)]; rfl,
        h.p.2.keep (fun _ h ↦ h) fun q hq ↦ hsm q hq (by rintro ⟨_, h, _⟩; cases h)⟩
  refine h198.walk T.ok T.pc W198 ⟨rfl, trivial⟩ ⟨fun st2 hl2 ↦ ?_, trivial⟩
  obtain ⟨-, g71, g110, hF⟩ := h198.p
  have hnw1 : NoWrap b.s 1512 := by unfold NoWrap at hnw ⊢; omega
  have hin : ∀ q, InRange b.s 1512 q → InRange b.s (24 * 64) q := fun q hq ↦ by rw [inRange_iff hnw1] at hq; rw [inRange_iff hnw]; omega
  have hpt : NoWrap (b.s + BitVec.ofNat 64 (24 * (64 - 1))) 24 := (Bl.byte h.hp (Bl.part hbl (o := 24 * (64 - 1)) (n := 24) (by show 24 * (64 - 1) + 24 ≤ 24 * 64; decide) (by decide))).1
  refine (h198.memset (B := c204) (P' := fun g d ↦ Gh y t o b g ∧ g 110 = b.s + BitVec.ofNat 64 (24 * (64 - 1)) ∧ g 71 = b.s ∧ Zs (Body.Facts new l) 24 3 b.s (64 - 1) d.dmem) T.ok hl2.1 hl2.2.2
    (by rw [T.F]; omega) e198.2.1 (dst := b.s) (n := 1512) ((hl2.1.regs .rdi _ e198.2.2.1).trans g71) (by rw [show NativeRustcX64.reg st2.data .rdx = _ from hl2.1.regs .rdx _ e198.2.2.2.1]; rfl) hnw1 (by decide)
    (fun q hq ↦ .inr (.inr ⟨_, hbl, hin q hq⟩)) rfl (by rw [T.F]; exact e198.1) (fun q hq ↦ .inr (HAt.offRegs T (h := h198) (L.cut_shape _ _ _ _ _ _ _ _ _) ⟨_, hbl, hin q hq⟩ fun h' ↦ ?_))
    (T.good63 (p := b.s) hbl (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨h.1, h.2.2.1, h.2.1⟩) fun d2 hp2 hsm hleft hz ↦ ?_).bindR fun st3 h3 ↦ ?_
  · rw [g110, inRange_iff hpt, ChunkWalk.toNat_off hnw (by decide : 24 * (64 - 1) < 24 * 64)] at h'
    rw [inRange_iff hnw1] at hq
    omega
  · have hsub : ∀ q, InLim (c198.envAt k (gOf [(110, .bin .add .W64 (.var 71) (.lit 1512))] (c191.envAt k g st.data)) st1.data) [(33, 0, 24)] q ∨ InRange b.s 1512 q → InRange b.s (24 * 64) q := fun q hq ↦ by
      rcases hq with hq | hq
      · have := lim33 (L.cut_shape _ _ _ _ _ _ _ _ _) (by rw [g110]; exact hpt) hq
        rw [g110, inRange_iff hpt, ChunkWalk.toNat_off hnw (by decide : 24 * (64 - 1) < 24 * 64)] at this
        rw [inRange_iff hnw]; omega
      · exact hin q hq
    refine ⟨h198.p.1.loop rfl rfl, g110, g71, ⟨?_, hF.step h.hp hbl hne fun q hq hq' ↦ hsm q hq fun h ↦ hq' (hsub q h)⟩⟩
    refine Zf.of_bytes (by decide) fun i hi ↦ (hz i hi).trans ?_
    rw [show NativeRustcX64.reg st2.data .rsi = _ from hl2.1.regs .rsi _ e198.2.2.2.2]; rfl
  have v := h3.p.1.nv n
  refine h3.walk T.ok T.pc W204 ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · have := cond_nb hl.2.1.1 (by nums v n.prods; omega)
    nums_at v n.prods at this; omega
  obtain ⟨-, hF2⟩ := HAt.last (z := 3) T (L.cut_shape _ _ _ _ _ _ _ _ _) (h3.imp fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩) (by decide) hbl hne (by decide) hl.1 e204.1 z204
  refine HAt.alloc (h := h3) (b := b) (u := fun p' ↦ { b with d := p' }) T hl.1 hl.2.2 e204.2 (n := 32 * y.P) ?_ (by omega) rfl e204.1 (h3.p.1.loop rfl rfl) (by decide) ?_
    (L.cut_shape _ _ _ _ _ _ _ _ _) rfl hF2 ?_ ?_
  · rw [show NativeRustcX64.reg st'.data .rdi = _ from hl.1.regs .rdi _ v204, nv_eval _ (by nums v n.prods)]; nums v n.prods
    rw [BitVec.toNat_ofNat]; omega
  · intro p' i h1 h2
    by_cases h : i = 72
    · subst h; rfl
    · rw [ite_eq_right h]; exact G_d h
  · intro g' st2 h2 h0 hrf
    have z : g' 72 = 0 := h2.p 72 (by decide) (by decide)
    refine HAt.refused T h2 h2.p (by decide) h0 hrf W217 ⟨trivial, trivial, trivial, trivial, trivial⟩ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl N4906 rfl rN.2.2.2.1 ?_
    exact ⟨.inl ⟨n217, rfl⟩, .inr fun h ↦ nullF h.2.1 z, .inr fun h ↦ nullF h.2.2.1 z, .inr fun h ↦ nullF h.2.2.1 z, trivial⟩
  · intro p' g' st2 h2 h0 _
    exact hnext p' g' st2 h2 h0

/-- **The pending fold's block**: the pending dots are cleared, then it is asked for. -/
theorem setup_f (T : Tk x k kf ka kd y t o) {N : Nat} (hbl : (b.d, 32 * y.P) ∈ new) (hne : ∀ q ∈ l, q.1 ≠ (b.d, 32 * y.P)) (hd : b.d ≠ 0)
    (h : HAt x k c217 new (fun g d ↦ Gh y t o b g ∧ Body.Facts new l d.dmem) g st)
    (hnext : ∀ p g' st', HAt x k c289 ((p, 1544) :: new) (fun g d ↦ Gh y t o { b with f := p } g ∧ Body.Facts ((p, 1544) :: new) (((b.d, 32 * y.P), Zf b.d 32 1 y.P) :: l) d.dmem) g' st' → p ≠ 0 →
      x.c.Go N ((p, 1544) :: new ++ x.old) st') : x.c.Go (N + 1) (new ++ x.old) st := by
  have n := T.nums
  have v := h.p.1.nv n
  have h2 := n.P0
  have h3 : y.P ≤ nB y * y.P := Nat.le_mul_of_pos_left _ (by have := n.lohi; have := n.hiB; omega)
  have h4 := n.PB
  have pr := n.prods
  have g72 : g 72 = b.d := h.p.1 72 (by decide) (by decide)
  have hv := v.v31
  have into : Eventually (x.c.tr (new ++ x.old)) (FillAt x k y t o b new (Body.Facts new l) b.d y.P c236 c251 c256) st := by
    refine h.walk T.ok T.pc W217 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · exact absurd (g72.symm.trans (nullT hl.2.1.1)) hd
    · have := cond_nb hl.2.1.1 (by nums v pr; omega)
      nums_at v pr at this
      exact .done _ (fillC.inE T h h.p.1 h.p.2 hbl hl e217a g72 this)
    · have a := cond_nb hl.2.1.2.1 (by nums v pr; omega)
      nums_at v pr at a
      have a' := cond_nb hl.2.1.1 (by nums v pr; omega)
      nums_at v pr at a'
      exact .done _ (fillC.in1 T h h.p.1 h.p.2 hbl hl e217b g72 (by omega) (by omega) (by rw [v217.1]; exact cntB_eval hv h2))
    · have a := cond_nb hl.2.1.2.1 (by nums v pr; omega)
      nums_at v pr at a
      have a' := cond_nb hl.2.1.1 (by nums v pr; omega)
      nums_at v pr at a'
      exact .done _ (fillC.in8 T h h.p.1 h.p.2 hbl hl e217c g72 (by omega) (by rw [v217.2.1]; exact cntA_eval hv h2) (by rw [v217.2.2]; exact cntB_eval hv h2))
  refine go_call (into.bindR fun st1 hF ↦ (fillC.fill T hbl (by omega) (fun d d' hq hs ↦ hq.step h.hp hbl hne hs) hF).bindR fun st2 ⟨g2, h2'⟩ ↦ ?_)
  refine h2'.walk T.ok T.pc W256 ⟨rfl, trivial⟩ ⟨fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  obtain ⟨-, hF2⟩ := HAt.last (z := 1) T fillC.sE h2' h2 hbl hne fillC.sz hl.1 e256.1 z256
  refine HAt.alloc (h := h2') (b := b) (u := fun p' ↦ { b with f := p' }) T hl.1 hl.2.2 e256.2.1 (n := 1544) ?_ (by decide) rfl e256.1 (h2'.p.1.loop rfl rfl) (by decide) ?_
    (L.cut_shape _ _ _ _ _ _ _ _ _) rfl hF2 ?_ ?_
  · rw [show NativeRustcX64.reg st'.data .rdi = _ from hl.1.regs .rdi _ e256.2.2]; rfl
  · intro p' i h1 h2
    by_cases h : i = 73
    · subst h; rfl
    · rw [ite_eq_right h]; exact G_f h
  · intro g' st2 h2 h0 hrf
    refine HAt.refused T h2 h2.p (by decide) h0 hrf W289 ⟨trivial, trivial, trivial⟩ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl N264 rfl rN.2.1 ?_
    exact ⟨.inl ⟨n289, rfl⟩, .inr fun h ↦ nullF h.1 (h2.p 73 (by decide) (by decide)), trivial⟩
  · intro p' g' st2 h2 h0 _
    exact hnext p' g' st2 h2 h0

/-- **The mass's block**: the pending fold's tag is cleared, then it is asked for. -/
theorem setup_m (T : Tk x k kf ka kd y t o) {N : Nat} (hbl : (b.f, 1544) ∈ new) (hne : ∀ q ∈ l, q.1 ≠ (b.f, 1544)) (hd : b.f ≠ 0)
    (h : HAt x k c289 new (fun g d ↦ Gh y t o b g ∧ Body.Facts new l d.dmem) g st)
    (hnext : ∀ p g' st', HAt x k c299 ((p, 24) :: new) (fun g d ↦ Gh y t o { b with m := p } g ∧ Body.Facts ((p, 24) :: new) (((b.f, 1544), fun d ↦ W8 d b.f 0) :: l) d.dmem) g' st' → p ≠ 0 →
      x.c.Go N ((p, 24) :: new ++ x.old) st') : x.c.Go (N + 1) (new ++ x.old) st := by
  have g73 : g 73 = b.f := h.p.1 73 (by decide) (by decide)
  have b8 : Bl new b.f 8 := by
    have := Bl.part hbl (o := 0) (n := 8) (by show 0 + 8 ≤ 1544; decide) (by decide)
    rwa [show (b.f, 1544).1 + BitVec.ofNat 64 0 = b.f from BitVec.add_zero _] at this
  refine go_call (h.walk T.ok T.pc W289 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩)
  · exact absurd (g73.symm.trans (nullT hl.2.1.1)) hd
  have h1 := h.to (P' := fun g d ↦ Gh y t o b g ∧ Body.Facts new l d.dmem) T.ok
    (T.good1 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun g _ h ↦ ⟨h.1, by rw [h.1 73 (by decide) (by decide)]; exact b8⟩) T.F hl e289 fun _ hsm ↦
      ⟨h.p.1.loop rfl rfl, h.p.2.keep (fun _ h ↦ h) fun q hq ↦ hsm q hq (by rintro ⟨_, h, _⟩; cases h)⟩
  have g73' := h1.p.1 73 (by decide) (by decide)
  refine h1.walk T.ok T.pc W295 ⟨rfl, trivial⟩ ⟨fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  obtain ⟨-, hF2⟩ := HAt.partW T (h := h1) (L.cut_shape _ _ _ _ _ _ _ _ _) g73' hbl (by show 8 ≤ 1544; decide) h1.p.2 hne hl.1 e295.1
  have hz := zeros_at z295 (by decide) hl.1 (base33 (L.cut_shape _ _ _ _ _ _ _ _ _)) (by decide) 0 (by decide) 0 (by decide)
  rw [g73'] at hz
  refine HAt.alloc (h := h1) (b := b) (u := fun p' ↦ { b with m := p' }) T hl.1 hl.2.2 e295.2.1 (n := 24) ?_ (by decide) rfl e295.1 (h1.p.1.loop rfl rfl) (by decide) ?_
    (L.cut_shape _ _ _ _ _ _ _ _ _) rfl (hF2.cons hbl (On.w8 (h.hp.noWrap hbl) (by decide)) hz.zero) ?_ ?_
  · rw [show NativeRustcX64.reg st'.data .rdi = _ from hl.1.regs .rdi _ e295.2.2]; rfl
  · intro p' i h1 h2
    by_cases h : i = 74
    · subst h; rfl
    · rw [ite_eq_right h]; exact G_m h
  · intro g' st2 h2 h0 hrf
    refine HAt.refused T h2 h2.p (by decide) h0 hrf W299 ⟨trivial, trivial, trivial⟩ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl N4915 rfl rN.2.2.2.2.1 ?_
    refine ⟨.inr fun h ↦ ?_, .inl ⟨n299, rfl⟩, trivial⟩
    have h : (!(nullS 74).eval (c299.envAt k g' st2.data)) = true := h.1
    exact nullF (A := c299) (st := st2) (by simpa using h) (h2.p 74 (by decide) (by decide))
  · intro p' g' st2 h2 h0 _
    exact hnext p' g' st2 h2 h0

/-- **To the sweeps**: the mass is cleared, and the frame's local of the finish. -/
theorem setup_end (T : Tk x k kf ka kd y t o) (hbl : (b.m, 24) ∈ new) (hne : ∀ q ∈ l, q.1 ≠ (b.m, 24)) (hd : b.m ≠ 0)
    (h : HAt x k c299 new (fun g d ↦ Gh y t o b g ∧ Body.Facts new l d.dmem) g st) :
    Eventually (x.c.tr (new ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3316 new (fun g d ↦ Gh y t o b g ∧ Body.Facts new (((b.m, 24), Zf b.m 24 3 1) :: l) d.dmem) g' st') st := by
  have hx := T.ok
  have hroom := T.room
  have n := T.nums
  have g74 : g 74 = b.m := h.p.1 74 (by decide) (by decide)
  refine h.walk T.ok T.pc W299 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  swap
  · exact absurd (g74.symm.trans (nullT (by have h : (!(nullS 74).eval (c299.envAt k g st.data)) = false := hl.2.1.1; simpa using h))) hd
  have h1 := h.to (P' := fun g d ↦ Gh y t o b g ∧ Body.Facts new l d.dmem) T.ok
    (T.good1 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun g _ h ↦ ⟨h.1, by rw [h.1 74 (by decide) (by decide)]; exact ⟨_, hbl, Part.whole (c := (b.m, 24)) (by show 0 < 24; decide)⟩⟩) T.F hl e299 fun _ hsm ↦
      ⟨h.p.1.loop rfl rfl, h.p.2.keep (fun _ h ↦ h) fun q hq ↦ hsm q hq (by rintro ⟨_, h, _⟩; cases h)⟩
  have g74' := h1.p.1 74 (by decide) (by decide)
  refine h1.walk T.ok T.pc W361 ⟨rfl, trivial⟩ ⟨fun st2 hl2 ↦ ?_, trivial⟩
  obtain ⟨hp2, hF2⟩ := HAt.partW T (h := h1) (L.cut_shape _ _ _ _ _ _ _ _ _) g74' hbl (Nat.le_refl _) h1.p.2 hne hl2.1 e361.1
  have hz : Zf b.m 24 3 1 st2.data.dmem := by
    have := zeros_at z361 (by decide) hl2.1 (base33 (L.cut_shape _ _ _ _ _ _ _ _ _)) (by decide)
    rwa [g74'] at this
  have hF3 := hF2.cons hbl (On.zf (s := 24) (N := 1) (z := 3) (h.hp.noWrap hbl) (by decide)) hz
  have hfb := hx.fb h1.at2.fixed
  have hr := hx.rsp
  have hr2 := hx.room
  rw [T.F] at hfb hr2
  have v := h1.p.1.nv n
  generalize gOf [] (c299.envAt k g st.data) = g1 at *
  have ed : (g1 17 + BitVec.ofNat 64 3744).toNat = (rspOf x.m0).toNat - 11984 + 3744 := by rw [toNat_add_ofNat _ _ (by omega)]; omega
  have wd : NoWrap (g1 17 + BitVec.ofNat 64 3744) 8192 := by unfold NoWrap; omega
  have db : ∀ q, InRange (g1 17 + BitVec.ofNat 64 3744) 8192 q → x.Bd q := fun q hq ↦ by
    rw [inRange_iff wd, ed] at hq
    unfold Fx.Bd; rw [T.F]; omega
  have b0 : (c361.envAt k g1 st1.data).regions[0]? = some (g1 17, 11992) := by show (c361.regions g1)[0]? = _; rw [Cut.regions_get]; rfl
  refine (h1.memset (B := c3316) (σ := [(76, wat W361.S0 0 312)]) (res := []) (lim := [(33, 0, 24)]) (clim := [(0, 3744, 11936)]) (P' := fun g d ↦ Gh y t o b g ∧ Body.Facts new (((b.m, 24), Zf b.m 24 3 1) :: l) d.dmem) T.ok hl2.1 hl2.2.2 (by rw [T.F]; omega) e361.2.1
    (dst := g1 17 + BitVec.ofNat 64 3744) (n := 8192) ?_ (by rw [show NativeRustcX64.reg st2.data .rdx = _ from hl2.1.regs .rdx _ e361.2.2.2.1]; rfl) wd (by decide)
    (fun q hq ↦ .inl (db q hq)) rfl (by rw [T.F]; exact e361.1)
    (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, _, _, b0, by rw [inRange_iff wd, ed] at hq; simp only; omega⟩)
    (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h.1⟩) fun d2 hp3 hsm hleft _ ↦ ?_).monoR fun st3 h3 ↦ ⟨_, h3⟩
  · refine (hl2.1.regs .rdi _ e361.2.2.1).trans ?_
    exact congrArg (· + BitVec.ofInt 64 3744) (Env.base_eq b0)
  · refine ⟨?_, hF3.keep (fun _ h ↦ h) fun q hq ↦ hleft q (.inr hq) fun h' ↦ hx.live_off hp2 hq ((hx.scrR q).2 ?_)⟩
    · refine h1.p.1.next (σ := [(76, wat W361.S0 0 312)]) rfl fun q hq _ ↦ ?_
      obtain rfl := List.mem_singleton.mp hq
      show (wat W361.S0 0 312).eval _ = y.sp + BitVec.ofNat 64 (8 * w1 y t)
      rw [v361]
      show BinOp.apply .add .W64 (g1 66) (Sym.eval _ (.bin .mul .W64 (.bin .shl .W64 (.var 62) (.lit 10)) (.lit 8))) = _
      rw [ChunkWalk.add64, h1.p.1 66 (by decide) (by decide), nv_eval _ (by nums v n.prods)]; nums v n.prods
      show y.sp + BitVec.ofNat 64 (8 * w0 y t) + _ = _
      have e : 8 * w0 y t + lo y t * 1024 * 8 = 8 * w1 y t := by unfold w1; omega
      rw [shift_add, e]
    · have := db q h'
      unfold Fx.Bd at this; rw [T.F] at this; omega

omit [Host] in
theorem getD_replicate {α : Type} (n i : Nat) (a : α) : (Array.replicate n a).getD i a = a := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

/-- **The cleared blocks are the projection before the sweeps.** -/
theorem pj_new (T : Tk x k kf ka kd y t o) {d : DataMem} {q s p f m : BitVec 64} (h1 : Zf q 24 3 (y.P * len y t) d) (h2 : Zf s 24 3 64 d) (h3 : Zf p 32 1 y.P d) (h4 : W8 d f 0)
    (h5 : Zf m 24 3 1 d) : Pj y t { q, s, d := p, f, m } (P0 y t) d := by
  obtain ⟨_, hs⟩ := T.sh
  have hr := hs.rings
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_, fun i hi e he ↦ ?_, ?_, fun a ha ↦ ?_, ?_⟩
  · show (Array.replicate _ _).size = _; rw [Array.size_replicate, Nat.mul_comm]; rfl
  · show (Array.replicate _ _).size = _; rw [Array.size_replicate, hr]; rfl
  · exact Array.size_replicate
  · exact Array.size_replicate.trans hr
  · exact Array.size_replicate.trans hr
  · exact (Els.of_zf h1).congr fun i _ ↦ getD_replicate _ _ _
  · exact (Els.of_zf h2).congr fun i _ ↦ getD_replicate _ _ _
  · have : (P0 y t).dots.getD i none = none := getD_replicate _ _ _
    rw [this]; exact h3 i hi 0 (by decide)
  · cases (show (P0 y t).dots.getD i none = none from getD_replicate _ _ _).symm.trans he
  · rw [show (P0 y t).folds.getD 0 none = none from getD_replicate _ _ _]; exact h4
  · cases (show (P0 y t).folds.getD 0 none = none from getD_replicate _ _ _).symm.trans ha
  · exact (Els.of_zf h5).congr fun i _ ↦ getD_replicate _ _ _

/-- The newest block is none of the others. -/
theorem Hp.newest {c : BitVec 64 × Nat} {d : MachineData} (h : Hp x (c :: new) d) : ∀ c' ∈ new, c' ≠ c := fun c' hc' e ↦ by
  subst e
  have hb := h.blk c' (List.mem_cons_self ..)
  have hq : InRange c'.1 c'.2 (c'.1 + BitVec.ofNat 64 0) := inRange_lt hb.pos
  exact (List.pairwise_cons.mp h.sep).1 c' hc' _ hq hq

/-- **The setup.** -/
theorem setup (T : Tk x k kf ka kd y t o) : Setup x k y t o := fun N g st h hnext ↦ by
  refine go_run (bs := x.old) ((show Eventually (x.c.tr x.old) _ st from head T h).monoR fun st0 ⟨g0, h0⟩ ↦ .inr ?_)
  refine setup_q T (N := N + 4) h0 fun q g1 st1 h1 q0 ↦ ?_
  refine setup_s T (N := N + 3) h1 q0 fun s g2 st2 h2 s0 ↦ ?_
  have a1 := Hp.newest h2.hp
  refine setup_d T (N := N + 2) (b := { q, s }) (by simp) (by simpa using a1) s0 h2 fun d g3 st3 h3 d0 ↦ ?_
  have a2 := Hp.newest h3.hp
  refine setup_f T (N := N + 1) (b := { q, s, d }) (by simp) (by simpa using a2) d0 h3 fun f g4 st4 h4 f0 ↦ ?_
  have a3 := Hp.newest h4.hp
  refine setup_m T (N := N) (b := { q, s, d, f }) (by simp) (by simpa using a3) f0 h4 fun m g5 st5 h5 m0 ↦ ?_
  have a4 := Hp.newest h5.hp
  refine go_run ((setup_end T (b := { q, s, d, f, m }) (by simp) (by simpa using a4) m0 h5).monoR fun st6 ⟨g6, h6⟩ ↦ .inr ?_)
  refine hnext { q, s, d, f, m } g6 st6 (h6.imp fun hp ↦ ⟨hp.1, ?_⟩)
  have H := hp.2.h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
  exact pj_new T H.2.2.2.2 H.2.2.2.1 H.2.2.1 H.2.1 H.1

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.setup
