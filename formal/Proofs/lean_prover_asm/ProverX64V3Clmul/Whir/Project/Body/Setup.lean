module

public import ProverX64V3Clmul.Whir.Project.Body.Head
public import ProverX64V3Clmul.Whir.Project.Body.Values

/-!
# The closure of `Terms::project`: the setup

The five blocks of a projection, each allocated and cleared: the dots (`setup_q`), the sums (`setup_s`), the pending dots (`setup_d`), the pending fold (`setup_f`) and its mass (`setup_m`).
`setup : Setup`: they are the projection before the sweeps.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {A B : Cut2} {new : List (BitVec 64 × Nat)}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {l : List ((BitVec 64 × Nat) × (DataMem → Prop))} {W : List Write} {j n : Nat}

omit [Host] in
/-- What the check of a call says of the walk before it. -/
theorem callC_leaf {F : Nat} {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {S : SState} {lim clim : List (Nat × Nat × Nat)} (h : callC F σ res A B S lim clim = true) :
    writesWithin S ((0, 0, F) :: lim) = true ∧ ∀ q ∈ lim, q.1 ∈ A.born ∧ q.2.2 ≤ sizeAt A.toCut q.1 := by
  simp only [callC, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [callOk2, Bool.and_eq_true] at h1
  exact ⟨h1.1.1.1.1.2, h3⟩

theorem base33 (hs : Walk.Shape { L0 with words := W } [] [] [(j, n)] A) {d : MachineData} : (A.envAt k g d).regions[33]? = some (g j, n) := by
  show (A.regions g)[33]? = _; rw [Cut.regions_get, hs.rs]; rfl

/-- The written part of a block, by its bytes. -/
theorem lim33 (hs : Walk.Shape { L0 with words := W } [] [] [(j, n)] A) {d : MachineData} (hw : NoWrap (g j) n) {q : BitVec 64} (h : InLim (A.envAt k g d) [(33, 0, n)] q) : InRange (g j) n q := by
  obtain ⟨t', ht, bb, sz, hh, e1, e2⟩ := h
  obtain rfl := List.mem_singleton.mp ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((base33 hs).symm.trans hh))
  exact (inRange_iff hw).2 ⟨by simpa only [Nat.add_zero] using e1, e2⟩

/-- **The last element of a fill**, which the walk to the next call clears. -/
theorem HAt.last {s z : Nat} {p : BitVec 64} {N : Nat} (T : Tk x k kf ka kd y t o) (hs : Walk.Shape { L0 with words := W } [] [] [(110, s)] A)
    (h : HAt x k A new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * (N - 1)) ∧ Zs (Body.Facts new l) s z p (N - 1) d.dmem) g st) (hN : 0 < N) (hbl : (p, s * N) ∈ new)
    (hn : ∀ q ∈ l, q.1 ≠ (p, s * N)) (hz : 8 * z ≤ s ∧ s % 8 = 0 ∧ 0 < s ∧ s ≤ 32) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {clim : List (Nat × Nat × Nat)} (hok : callC 11984 σ res A B S [(33, 0, s)] clim = true) (hzs : zeros S s z 1 = true) :
    Hp x new st1.data ∧ Body.Facts new (((p, s * N), Zf p s z N) :: l) st1.data.dmem := by
  obtain ⟨hw, hl⟩ := callC_leaf hok
  obtain ⟨hp1, hsm⟩ := h.leaf T.ok hm (by rw [T.F]; exact hw) hl
  obtain ⟨hg, h110, hZ⟩ := h.p
  have hnw := h.hp.noWrap hbl
  have hle : s * (N - 1) + s = s * N := by rw [← Nat.mul_succ]; congr 1; omega
  have hpart : NoWrap (p + BitVec.ofNat 64 (s * (N - 1))) s := (Bl.byte h.hp (Bl.part hbl (o := s * (N - 1)) (n := s) (by show _ ≤ s * N; omega) hz.2.2.1)).1
  have hlast := zeros_at hzs hz hm (base33 hs) (by omega)
  rw [h110] at hlast
  have := hZ.next hz.1 hbl hnw (n := 1) (by omega) hsm (by rw [Nat.mul_one, ← h110]; exact fun q hq ↦ lim33 hs (by rw [h110]; exact hpart) hq)
    (fun d d' hq hd ↦ hq.step h.hp hbl hn hd) hlast
  rw [show N - 1 + 1 = N by omega] at this
  exact ⟨hp1, this.q.cons hbl (On.zf hnw hz.1) this.z⟩

theorem nullT (h : (nullS j).eval (A.envAt k g st.data) = true) : g j = 0 := by rw [nullS_eval] at h; exact of_decide_eq_true h
theorem nullF (h : (nullS j).eval (A.envAt k g st.data) = false) : g j ≠ 0 := by rw [nullS_eval] at h; exact of_decide_eq_false h

/-- The ghosts of a loop do not count. -/
theorem Gh.loop (h : Gh y t o b g) {E : Env} (hE : E.vars = g) {σ : List (Nat × Sym)} (hσ : σ.all (fun p ↦ decide (93 ≤ p.1)) = true) : Gh y t o b (gOf σ E) :=
  h.next hE fun p hp h93 ↦ by have := of_decide_eq_true (List.all_eq_true.mp hσ p hp); omega

/-! ## The ways into a fill -/

section
variable {s z N : Nat} {a8 a1 aE : Cut2} {p : BitVec 64} {S : SState} {i : Nat} {cs : List (SBool × Bool)}

/-- A walk's leaf that writes the frame only keeps the facts about the blocks. -/
theorem HAt.frameOnly (T : Tk x k kf ka kd y t o) (h : HAt x k A new P g st) (hm : Match (A.envAt k g st.data) S st1.data) (hw : writesWithin S [(0, 0, 11984)] = true) (hF : Body.Facts new l st.data.dmem) :
    Body.Facts new l st1.data.dmem :=
  hF.keep (fun _ h ↦ h) fun q hq ↦ (h.leaf T.ok hm (lim := []) (by rw [T.F]; exact hw) (by simp)).2 q hq (by rintro ⟨_, h, _⟩; cases h)

theorem FillCode.in8 (F : FillCode s z W a8 a1 aE) (T : Tk x k kf ka kd y t o) (h : HAt x k A new P g st) (hg : Gh y t o b g) (hF : Body.Facts new l st.data.dmem) (hbl : (p, s * N) ∈ new)
    (hl : (⟨cs, S, .at a8.i⟩ : Leaf).Holds (A.envAt k g st.data) k st1) (he : edgeC 11984 (sFill S j) A a8 S = true) (hj : g j = p) (h9 : 9 ≤ N)
    (v1 : ((rv S .rdx).eval (A.envAt k g st.data)).toNat = (N - 1) / 8 * 8) (v2 : ((rv S .rax).eval (A.envAt k g st.data)).toNat = (N - 1) % 8) :
    FillAt x k y t o b new (Body.Facts new l) p N a8 a1 aE st1 := by
  have h0 := F.sz.2.2.1
  refine .inl ⟨h9, _, h.to T.ok (T.good1 F.s8 F.al.1 fun g d h ↦ ⟨h.1, ?_⟩) T.F hl he fun _ hs ↦ ⟨hg.loop rfl rfl, hj, v1, v2, hF.keep (fun _ h ↦ h) fun q hq ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h)⟩⟩
  rw [h.2.1, Nat.mul_comm 8 s]
  have := Bl.part hbl (o := 0) (n := s * 8) (by show _ ≤ s * N; rw [Nat.zero_add]; exact Nat.mul_le_mul_left _ (by omega)) (by omega)
  rwa [show (p, s * N).1 + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at this

theorem FillCode.in1 (F : FillCode s z W a8 a1 aE) (T : Tk x k kf ka kd y t o) (h : HAt x k A new P g st) (hg : Gh y t o b g) (hF : Body.Facts new l st.data.dmem) (hbl : (p, s * N) ∈ new)
    (hl : (⟨cs, S, .at a1.i⟩ : Leaf).Holds (A.envAt k g st.data) k st1) (he : edgeC 11984 (sFill S j) A a1 S = true) (hj : g j = p) (h2 : 2 ≤ N) (h8 : N ≤ 8)
    (v2 : ((rv S .rax).eval (A.envAt k g st.data)).toNat = (N - 1) % 8) :
    FillAt x k y t o b new (Body.Facts new l) p N a8 a1 aE st1 := by
  have h0 := F.sz.2.2.1
  refine .inr (.inl ⟨h2, h8, _, h.to T.ok (T.good1 F.s1 F.al.2.1 fun g d h ↦ ⟨h.1, ?_⟩) T.F hl he fun _ hs ↦ ⟨hg.loop rfl rfl, hj, v2, hF.keep (fun _ h ↦ h) fun q hq ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h)⟩⟩)
  rw [h.2.1]
  have := Bl.part hbl (o := 0) (n := s) (by show _ ≤ s * N; rw [Nat.zero_add]; exact Nat.le_mul_of_pos_right _ (by omega)) h0
  rwa [show (p, s * N).1 + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at this

theorem FillCode.inE (F : FillCode s z W a8 a1 aE) (T : Tk x k kf ka kd y t o) (h : HAt x k A new P g st) (hg : Gh y t o b g) (hF : Body.Facts new l st.data.dmem) (hbl : (p, s * N) ∈ new)
    (hl : (⟨cs, S, .at aE.i⟩ : Leaf).Holds (A.envAt k g st.data) k st1) (he : edgeC 11984 [(110, .var j)] A aE S = true) (hj : g j = p) (h1 : N = 1) :
    FillAt x k y t o b new (Body.Facts new l) p N a8 a1 aE st1 := by
  have h0 := F.sz.2.2.1
  refine .inr (.inr ⟨h1, _, h.to T.ok (T.good1 F.sE F.al.2.2 fun g d h ↦ ⟨h.1, ?_⟩) T.F hl he fun _ hs ↦ ⟨hg.loop rfl rfl, hj, hF.keep (fun _ h ↦ h) fun q hq ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h)⟩⟩)
  rw [h.2.1]
  have := Bl.part hbl (o := 0) (n := s) (by show _ ≤ s * N; rw [Nat.zero_add]; exact Nat.le_mul_of_pos_right _ (by omega)) h0
  rwa [show (p, s * N).1 + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at this

end

/-! ## The dots -/

section
variable {i : Nat} {p : BitVec 64}
theorem G_q (h : i ≠ 70) : G y t o { b with q := p } i = G y t o b i := by unfold G; split <;> first | rfl | exact absurd rfl h
theorem G_s (h : i ≠ 71) : G y t o { b with s := p } i = G y t o b i := by unfold G; split <;> first | rfl | exact absurd rfl h
theorem G_d (h : i ≠ 72) : G y t o { b with d := p } i = G y t o b i := by unfold G; split <;> first | rfl | exact absurd rfl h
theorem G_f (h : i ≠ 73) : G y t o { b with f := p } i = G y t o b i := by unfold G; split <;> first | rfl | exact absurd rfl h
theorem G_m (h : i ≠ 74) : G y t o { b with m := p } i = G y t o b i := by unfold G; split <;> first | rfl | exact absurd rfl h
theorem G_r (h : i ≠ 75) : G y t o { b with r := p } i = G y t o b i := by unfold G; split <;> first | rfl | exact absurd rfl h
end

/-- **The dots' block**: asked at the end of the head. -/
theorem setup_q (T : Tk x k kf ka kd y t o) {N : Nat} (h : HAt x k c83 [] (fun g _ ↦ Gh y t o {} g) g st)
    (hnext : ∀ p g' st', HAt x k c104 [(p, 24 * (y.P * len y t))] (fun g _ ↦ Gh y t o { q := p } g) g' st' → p ≠ 0 → x.c.Go N ((p, 24 * (y.P * len y t)) :: x.old) st') :
    x.c.Go (N + 1) x.old st := by
  have n := T.nums
  have v := h.p.nv n
  have h1 := n.lohi
  have h2 := n.P0
  have h3 : y.P * len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by unfold len; have := n.hiB; omega)
  have h4 := n.PB
  have h5 : 0 < y.P * len y t := Nat.mul_pos h2 (by unfold len; omega)
  have p := n.prods
  refine go_call (show Eventually (x.c.tr ([] ++ x.old)) _ st from h.walk T.ok T.pc W83 ⟨trivial, rfl, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩)
  · have := cond_nb hl.2.1.1 (by nums v p; omega)
    nums_at v p at this; omega
  · have hrdi : (NativeRustcX64.reg st'.data .rdi).toNat = 24 * (y.P * len y t) := by
      rw [show NativeRustcX64.reg st'.data .rdi = _ from hl.1.regs .rdi _ v83]; exact sz24_eval v.v65 (by omega)
    refine .done _ (.inr (HAt.alloc (h := h) (b := {}) (u := fun p ↦ { q := p }) T hl.1 hl.2.2 e83.2 hrdi (by omega) rfl e83.1 ?_ (by decide) ?_ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl (l := []) .nil ?_ ?_))
    · rw [s83_eq]
      refine h.p.next rfl fun q hq _ ↦ ?_
      obtain rfl := List.mem_singleton.mp hq
      show BinOp.apply .add .W64 (g 28) (Sym.eval _ (.bin .shl .W64 (.bin .mul .W64 (.var 30) (.var 60)) (.lit 3))) = y.sp + BitVec.ofNat 64 (8 * w0 y t)
      rw [ChunkWalk.add64, h.p 28 (by decide) (by decide), nv_eval _ (by nums v p)]; nums v p
      rw [Nat.mul_comm]; rfl
    · intro p i h1 h2
      by_cases h : i = 70
      · subst h; rfl
      · rw [ite_eq_right h]; exact G_q (b := {}) h
    · intro g' st2 h2 h0 hrf
      refine HAt.refused T h2 h2.p (by decide) h0 hrf W104 ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl N4899 rfl rN.2.2.1 ?_
      have z : g' 70 = 0 := h2.p 70 (by decide) (by decide)
      exact ⟨.inl ⟨n104, rfl⟩, .inr fun h ↦ nullF h.2.2.1 z, .inr fun h ↦ nullF h.2.2.1 z, .inr fun h ↦ nullF h.2.2.1 z, .inr fun h ↦ nullF h.2.2.1 z, trivial⟩
    · intro p g' st2 h2 h0 _
      exact hnext p g' st2 (h2.imp fun h ↦ h.1) h0
  · have := cond_nb hl.2.1.1 (by nums v p; omega)
    nums_at v p at this; omega

/-! ## The sums -/

/-- **The sums' block**: the dots are cleared, then the sums are asked for. -/
theorem setup_s (T : Tk x k kf ka kd y t o) {N : Nat} {p : BitVec 64} (h : HAt x k c104 [(p, 24 * (y.P * len y t))] (fun g _ ↦ Gh y t o { q := p } g) g st) (hp : p ≠ 0)
    (hnext : ∀ p' g' st', HAt x k c191 [(p', 1536), (p, 24 * (y.P * len y t))] (fun g d ↦ Gh y t o { q := p, s := p' } g ∧
      Body.Facts [(p', 1536), (p, 24 * (y.P * len y t))] [((p, 24 * (y.P * len y t)), Zf p 24 3 (y.P * len y t))] d.dmem) g' st' → p' ≠ 0 →
        x.c.Go N ((p', 1536) :: (p, 24 * (y.P * len y t)) :: x.old) st') :
    x.c.Go (N + 1) ((p, 24 * (y.P * len y t)) :: x.old) st := by
  have n := T.nums
  have v := h.p.nv n
  have h1 := n.lohi
  have h2 := n.P0
  have h3 : y.P * len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by unfold len; have := n.hiB; omega)
  have h4 := n.PB
  have h5 : 0 < y.P * len y t := Nat.mul_pos h2 (by unfold len; omega)
  have pr := n.prods
  generalize hM : y.P * len y t = M at *
  have hbl : (p, 24 * M) ∈ [(p, 24 * M)] := List.mem_singleton_self _
  have g70 : g 70 = p := h.p 70 (by decide) (by decide)
  have hv := v.v65.trans hM
  have into : Eventually (x.c.tr ([(p, 24 * M)] ++ x.old)) (FillAt x k y t o { q := p } [(p, 24 * M)] (Body.Facts [(p, 24 * M)] []) p M c124 c148 c165) st := by
    refine h.walk T.ok T.pc W104 ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · exact absurd (g70.symm.trans (nullT hl.2.1.1)) hp
    · have := cond_nb hl.2.1.1 (by nums v pr; omega)
      nums_at v pr at this; omega
    · have := cond_nb hl.2.1.2.1 (by nums v pr; omega)
      nums_at v pr at this
      exact .done _ (fillQ.inE T h h.p .nil hbl hl e104a g70 (by omega))
    · have a := cond_nb hl.2.1.2.1 (by nums v pr; omega)
      nums_at v pr at a
      have a' := cond_nb hl.2.1.1 (by nums v pr; omega)
      nums_at v pr at a'
      exact .done _ (fillQ.in1 T h h.p .nil hbl hl e104b g70 (by omega) (by omega) (by rw [v104.1]; exact cntB_eval hv h5))
    · have a := cond_nb hl.2.1.2.1 (by nums v pr; omega)
      nums_at v pr at a
      have a' := cond_nb hl.2.1.1 (by nums v pr; omega)
      nums_at v pr at a'
      exact .done _ (fillQ.in8 T h h.p .nil hbl hl e104c g70 (by omega) (by rw [v104.2.1]; exact cntA_eval hv h5) (by rw [v104.2.2]; exact cntB_eval hv h5))
  refine go_call (show Eventually (x.c.tr ([(p, 24 * M)] ++ x.old)) _ st from into.bindR fun st1 hF ↦ (fillQ.fill T hbl (by omega) (fun d d' hq hs ↦ hq.step h.hp hbl (by simp) hs) hF).bindR fun st2 ⟨g2, h2⟩ ↦ ?_)
  refine h2.walk T.ok T.pc W165 ⟨rfl, trivial⟩ ⟨fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  obtain ⟨-, hF2⟩ := HAt.last (z := 3) T fillQ.sE h2 h5 hbl (by simp) fillQ.sz hl.1 e165.1 z165
  refine HAt.alloc (h := h2) (b := { q := p }) (u := fun p' ↦ { q := p, s := p' }) T hl.1 hl.2.2 e165.2.1 (n := 1536) ?_ (by decide) rfl e165.1 (h2.p.1.loop rfl rfl) (by decide) ?_
    (L.cut_shape _ _ _ _ _ _ _ _ _) rfl hF2 ?_ ?_
  · rw [show NativeRustcX64.reg st'.data .rdi = _ from hl.1.regs .rdi _ e165.2.2]; rfl
  · intro p' i h1 h2
    by_cases h : i = 71
    · subst h; rfl
    · rw [ite_eq_right h]; exact G_s (b := { q := p }) h
  · intro g' st2 h2 h0 hrf
    refine HAt.refused T h2 h2.p (by decide) h0 hrf W191 ⟨trivial, trivial, trivial⟩ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl N177 rfl rN.1 ?_
    exact ⟨.inl ⟨n191, rfl⟩, .inr fun h ↦ nullF h.1 (h2.p 71 (by decide) (by decide)), trivial⟩
  · intro p' g' st2 h2 h0 _
    exact hnext p' g' st2 h2 h0

/-- **A walk that writes a first part of a block** keeps the facts about the others. -/
theorem HAt.partW (T : Tk x k kf ka kd y t o) (hs : Walk.Shape { L0 with words := W } [] [] [(j, n)] A) (h : HAt x k A new P g st) {c : BitVec 64 × Nat} (hg : g j = c.1) (hc : c ∈ new)
    (hn : n ≤ c.2) (hF : Body.Facts new l st.data.dmem) (hne : ∀ q ∈ l, q.1 ≠ c) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {clim : List (Nat × Nat × Nat)} (hok : callC 11984 σ res A B S [(33, 0, n)] clim = true) : Hp x new st1.data ∧ Body.Facts new l st1.data.dmem := by
  obtain ⟨hw, hl⟩ := callC_leaf hok
  obtain ⟨hp1, hsm⟩ := h.leaf T.ok hm (by rw [T.F]; exact hw) hl
  have hnw := h.hp.noWrap hc
  have hnw' : NoWrap c.1 n := by unfold NoWrap at hnw ⊢; omega
  refine ⟨hp1, hF.step h.hp hc hne fun q hq hq' ↦ hsm q hq fun h' ↦ hq' ?_⟩
  have := lim33 hs (by rw [hg]; exact hnw') h'
  rw [hg, inRange_iff hnw'] at this
  rw [inRange_iff hnw]; omega

/-- A cut whose written region is the last of `64` elements, found by the block's place. -/
theorem Tk.good63 (T : Tk x k kf ka kd y t o) {p : BitVec 64} (hbl : (p, 24 * 64) ∈ new) (hs : Walk.Shape { L0 with words := W } [] [] [(110, 24)] B) (ha : B.aliases = [(.var 71, 33, -1512)] ++ jobA)
    (h : ∀ g d, P g d → Gh y t o b g ∧ g 71 = p ∧ g 110 = p + BitVec.ofNat 64 (24 * (64 - 1))) : Good x k B new P := fun g d hP hp ↦ by
  obtain ⟨hg, h1, h2⟩ := h g d hP
  refine ⟨T.regs hg hs hp (by simp) (fun p hp ↦ ?_) (List.pairwise_singleton _ _), ali_ok hg (rest := [(110, 24)]) (by rw [hs.rs]; rfl) ha fun q hq ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hp
    rw [h2]; exact Bl.part hbl (by show 24 * (64 - 1) + 24 ≤ 24 * 64; decide) (by show 0 < 24; decide)
  · obtain rfl := List.mem_singleton.mp hq
    rw [show (B.envAt k g d).base 33 = g 110 from rs_base (p := (110, 24)) (by rw [hs.rs]; rfl), h2]
    show g 71 = _
    rw [h1, BitVec.add_assoc, show BitVec.ofNat 64 (24 * (64 - 1)) + BitVec.ofInt 64 (-1512) = 0 by decide]; exact (BitVec.add_zero _).symm

/-- What `memset` may write of a cut with one written region: bytes of a block that are not in the region. -/
theorem HAt.offRegs (T : Tk x k kf ka kd y t o) (hs : Walk.Shape { L0 with words := W } [] [] [(j, n)] A) (h : HAt x k A new P g st) {q : BitVec 64} (hq : ∃ c ∈ new, InRange c.1 c.2 q)
    (hn : ¬ InRange (g j) n q) : ¬ x.Fr q ∧ ¬ x.Rd q ∧ ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q := by
  obtain ⟨c, hc, hq⟩ := hq
  have hoff := T.ok.blk_off (h.hp.byte hc hq).2
  refine ⟨fun h' ↦ hoff.1 (T.ok.fr h'), hoff.2.2, fun r b m hr hb hin ↦ ?_⟩
  rcases hs.get hr hb with ⟨h1, h2, -⟩ | ⟨-, -, _, h, -⟩ | ⟨i, p, -, -, -, h1, rfl, rfl⟩
  · rcases h.regs.get r b m hr hb with ⟨-, -, hR⟩ | ⟨h', -⟩
    · obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hR.1).1 hin).1 ((inRange_iff hR.1).1 hin).2
      exact hoff.2.2 (hR.2.2 i hi)
    · exact h2 h'
  · cases h
  · rcases i with _ | i
    · obtain rfl := Option.some.inj h1
      exact hn hin
    · cases h1

end

end

end ProverX64V3Clmul.Whir.Project.Body
