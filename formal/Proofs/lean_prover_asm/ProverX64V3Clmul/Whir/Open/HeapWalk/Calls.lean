module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import ProverX64V3Clmul.Execute.LibSpecs

/-!
# The walk of a function that allocates: its calls

- `Eff`: a callee's effect on the heap. It keeps the blocks `kp`; of the bytes that the function may read, it changes only those of `W`.
- `HAt.call`: a walk's leaf at a call, and the next cut at the callee's return.
- `HAt.malloc`, `HAt.free`: the two allocator calls. `Eff.copy`: a callee that only writes `W` and its stack.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off apart_of)

@[expose] public section

/-- **A callee's effect**: it keeps the blocks `kp` and leaves `new'`; of the frame and of the live bytes it changes those of `W`. -/
structure Eff [Host] (x : Fx) (kp new' : List (BitVec 64 × Nat)) (d d' : MachineData) (W : BitVec 64 → Prop) : Prop where
  saved : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r
  hp : Hp x new' d'
  keep : ∀ c ∈ kp, c ∈ new'
  same : ∀ q, x.Fr q ∨ Live x kp q → ¬ W q → d'.dmem.get? q = d.dmem.get? q

/-- **The check of a call**: the walk before it writes the frame and `lim`; the callee writes the ranges `clim` of the cut. -/
def callC (F : Nat) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2) (S : SState) (lim clim : List (Nat × Nat × Nat)) (resM : List (Nat × Nat × Nat) := []) : Bool :=
  callOk2 σ res resM A B B.rs.length S ((0, 0, F) :: lim) clim [] && covered σ (exOf res resM) A B (0, 0, F) &&
    (lim.all fun q ↦ A.born.contains q.1 && Nat.ble q.2.2 (sizeAt A.toCut q.1)) &&
    clim.all fun q ↦ (Nat.beq q.1 0 && Nat.ble q.2.2 F) || (A.born.contains q.1 && Nat.ble q.2.2 (sizeAt A.toCut q.1))

end

public section

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new kp : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

theorem gC_low {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} (h : σ.all (fun q ↦ decide (18 ≤ q.1)) = true)
    (hr : (exOf res resM).all (fun j ↦ decide (18 ≤ j)) = true) (E : Env) (d : MachineData) {j : Nat} (hj : j < 18) : gC σ res resM E d j = E.vars j := by
  have hn : (exOf res resM).contains j = false := by
    rw [List.contains_eq_mem, decide_eq_false_iff_not]
    intro hm
    have := List.all_eq_true.mp hr j hm
    simp only [decide_eq_true_eq] at this
    omega
  rw [gC_gok σ res resM E d j hn]
  exact ChunkWalk.gOf_low (N := 18) (by simpa only [Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] using h) E hj

/-- **A walk's leaf at a call, and the next cut at its return**; `resM` are the callee's results in memory. The callee's contract is `hspec`; `hB` gives its effect, in which the cut's regions are parts of the blocks `kp` that it keeps, and
what it writes of them is in the ranges `clim`. -/
theorem HAt.call (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Stp : MachineState → Prop} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, Kraken.Labels.label! l⟩)
    (hPc : Pc st1.data) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM lim clim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim clim resM = true)
    (hkp : ∀ c ∈ kp, c ∈ new) (hRk : Regs x A kp g) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → InLim (A.envAt k g st.data) clim q ∨ (¬ x.Fr q ∧ ¬ x.Rd q ∧ ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q))
    {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ d2 : MachineData, Qc st1.data d2 → ∃ new', Eff x kp new' st1.data d2 W ∧ Regs x B new' (gC σ res resM (A.envAt k g st.data) d2) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2) = (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (Same x kp st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ W q) → P' new' (gC σ res resM (A.envAt k g st.data) d2) d2)) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new', HAt x k B new' (P' new') (gC σ res resM (A.envAt k g st.data) st2.data) st2) ∨ Stp st2) st1 := by
  simp only [callC, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have h1' := h1
  simp only [callOk2, Bool.and_eq_true] at h1'
  have hlow := h1'.1.1.1.1.1.1.1.1.1.1.1
  have hlow' := h1'.1.1.1.1.1.1.1.1.1.1.2
  have hwr := h1'.1.1.1.1.2
  obtain ⟨hp1, hs1⟩ := h.leaf hx hm hwr h3
  have hWb : ∀ {q}, (x.Wr q ∨ ∃ c ∈ kp, InRange c.1 c.2 q) → x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q := fun hq ↦ hq.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, hkp c hc, h⟩
  have hlk : ∀ {q}, Live x kp q → Live x new q := fun hq ↦ hq.imp_right hWb
  have hRfr := hRk.fr
  refine (At2.callS (Stp := Stp) h.at2 hm hpc hspec hPc hi h1 (H' := noH) (P' := fun g' d ↦ ∃ new', Hp x new' d ∧ Regs x B new' g' ∧ P' new' g' d)
    (Rc := fun q ↦ ¬ (x.Fr q ∨ Live x kp q) ∨ (W q ∧ ¬ x.Fr q ∧ ¬ x.Rd q ∧ ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q))
    (fun st2 hq ↦ ?_)).mono fun st2 hst ↦ hst.imp_left fun h2 ↦ ?_
  · obtain ⟨new', hE, hR', hal, hP⟩ := hB _ hq
    have hf : Fixed x.m0 x.F (gC σ res resM (A.envAt k g st.data) st2.data) := h.at2.fixed.of_low fun j hj ↦ gC_low hlow hlow' _ _ hj
    refine ⟨⟨fun q hq ↦ ?_, fun q hq ↦ .inl ?_, fun r b n hb i hi hc ↦ ?_, fun q hq hm ↦ ?_, hE.saved⟩, fun _ hc ↦ absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _), hal,
      hR'.bounds hx hf, fun q hq ↦ ?_, new', hE.hp, hR', hP fun q hl hn ↦ ?_⟩
    · have h1 := fun h' ↦ hq (.inl h')
      have h2 := fun h' ↦ hq (.inr (.inl h'))
      have h3 : x.Fr q ∨ Live x kp q := Classical.byContradiction fun h' ↦ h2 (.inl h')
      exact hE.same q h3 fun hw ↦ (hW q hw).elim h1 fun h' ↦ h2 (.inr ⟨hw, h'⟩)
    · rcases hq with hq | ⟨-, hq, hq', -⟩
      · exact fun h' ↦ hq (h'.imp_right .inl)
      · exact fun h' ↦ h'.elim hq hq'
    · by_cases hr : r = 0
      · subst hr
        obtain ⟨rfl, rfl⟩ := h.regs.frame hb
        have := (hx.frameB h.at2.fixed hi).1
        exact hc.elim (fun h' ↦ h' (.inl this)) fun h' ↦ h'.2.1 this
      · rcases hc with hc | ⟨-, -, -, hc⟩
        · exact hc (.inr (hRk.live hr hb hi))
        · exact hc r b n hr hb (inRange_lt hi)
    · have hq' : x.Fr q ∨ Live x kp q := Classical.byContradiction fun h' ↦ hq ⟨.inl h', .inl fun h'' ↦ h' (h''.imp_right .inl)⟩
      rcases hq' with hq' | hq'
      · exact (hE.hp.mapped (hx.st q (.inl (hx.fr hq'))).1).2
      · exact hE.hp.live hx (hq'.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, hE.keep c hc, h⟩))
    · have hcov : ∀ {q}, InLim (A.envAt k g st.data) [(0, 0, x.F)] q → InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty q := fun hq ↦
        covered_all (gC_gok σ res resM _ st2.data) (by simp [h2]) hq
      rcases hq with hq | hq
      · rw [h.regs.dirty] at hq
        rcases inLim_append.mp hq with hq | hq
        · rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, x.F), (0, 0, x.F)] ++ lim) q from hq) with ⟨r, hr, hq⟩ | hq
          · have : r = (0, 0, x.F) := by simpa using hr
            exact .inl (hcov ⟨r, by rw [this]; exact List.mem_singleton_self _, hq⟩)
          · exact .inr (.inr (.inl (hx.out h.hp (h.limW h3 hq))))
        · obtain ⟨r, hr, bb, sz, hb, e1, e2⟩ := hq
          rcases h4 r hr with ⟨e, e'⟩ | e
          · exact .inl (hcov ⟨(0, 0, x.F), List.mem_singleton_self _, bb, sz, by rw [← e]; exact hb, by simp only; omega, by simp only; omega⟩)
          · exact .inr (.inr (.inl (hx.out h.hp (h.limW (lim := [r]) (fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact e)
              ⟨r, List.mem_singleton_self _, bb, sz, hb, e1, e2⟩))))
      · exact hq.elim
    · exact (hE.same q (.inr hl) fun h' ↦ hn (.inr h')).trans (hs1 q (hlk hl) fun h' ↦ hn (.inl h'))
  · obtain ⟨new', h3, h4, h5⟩ := h2.p
    exact ⟨new', { h2 with p := trivial }, h3, h4, h5⟩

/-! ## What the callees take -/

/-- The callee's RSP at a walk's leaf. -/
theorem HAt.rsp (h : HAt x k A new P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hs : S.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 x.F := by
  have h1 := hm.regs .rsp _ hs
  rw [← base_eq h.at2.fixed]
  refine h1.trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (show (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) from by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl)]
  exact BitVec.add_zero _

/-- RSP at a cut, the callee's return slot below it. -/
theorem HAt.rspB (h : HAt x k A new P g st) {o : Nat} (hs : A.S.reg .rsp = some (.ptr 0 o)) : rspOf st.data = rspOf x.m0 - BitVec.ofNat 64 x.F + BitVec.ofNat 64 o := by
  have h1 := h.at2.m.regs .rsp _ hs
  rw [← base_eq h.at2.fixed]
  refine h1.trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
  rw [Env.base_eq (show (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) from by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl),
    BitVec.ofInt_natCast]

section
variable {d d' : MachineData} {Sg : Nat}

theorem Ok.low (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {q : BitVec 64} :
    (scratch d Sg q → scratch x.m0 x.S q ∧ ¬ x.Fr q) ∧ (scratchRet d Sg q → scratchRet x.m0 x.S q) := by
  have h1 := hx.rsp
  have e1 : (rspOf d).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
  have e2 : (rspOf d - BitVec.ofNat 64 Sg).toNat = (rspOf x.m0).toNat - x.F - Sg := by rw [toNat_sub (by omega), e1]
  rw [hx.scr, hx.scrR]
  unfold scratch scratchRet Fx.Fr
  rw [inRange_iff (by rw [e2]; omega), inRange_iff (by rw [e2]; omega), e2]
  have := hx.fal
  omega

/-- **What a library function asks of the runtime and the stack**, called at the frame's end. -/
theorem Ok.callee (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {σ : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d)
    (hdf : d.df = false) : RtPre x.rt Sg σ d ∧ CallRule d := by
  have h1 := hx.rsp
  have hp : Hp x new d := ⟨⟨σ, hh⟩, hdf⟩
  have e1 : (rspOf d).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
  have hs : ∀ {q}, scratchRet d Sg q → ¬ HeapBase x.σ0 x.m0 x.gv q := fun hq ↦ (hx.st _ (.inl ((hx.low hr hS).2 hq))).1
  refine ⟨⟨⟨by omega, by omega, fun i hi ↦ (hp.mapped (hs (inRange_lt hi))).2⟩, hh.rtAt.1, hh.rtAt.2.1, fun q hq ho ↦ hs hq (hh.own q ho), hh.rtAt.2.2, fun l hl i hi hq ↦ ?_⟩,
    .of_sub hx.al hr hx.fal hdf⟩
  exact (hx.st _ (.inl ((hx.low hr hS).2 hq))).2 l hl i hi rfl

/-- **The effect of a call that the runtime serves**: of the bytes that the function may read, it changes those of `G`. -/
theorem Eff.rt (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {σ σ' : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d)
    (hdf : d.df = false) {G Gr : BitVec 64 → Prop} (hpost : RtPostRel x.rt Sg σ σ' G Gr d d') {new' : List (BitVec 64 × Nat)}
    (hh' : Heap x.rt x.σ0 x.m0 x.St x.gv new' [] σ' d') (hdf' : d'.df = false) (h1 : ∀ c ∈ kp, c ∈ new) (h2 : ∀ c ∈ kp, c ∈ new') : Eff x kp new' d d' G := by
  have hp : Hp x new d := ⟨⟨σ, hh⟩, hdf⟩
  refine ⟨hpost.1.regs, ⟨⟨σ', hh'⟩, hdf'⟩, h2, fun q hq hn ↦ hpost.2.2.2.1 q fun hb ↦ ?_⟩
  have hm : (d.dmem.get? q).isSome ∧ ¬ σ.own q := by
    rcases hq with hq | hq | hq | ⟨c, hc, hq⟩
    · have := (hx.st q (.inl (hx.fr hq))).1
      exact ⟨(hp.mapped this).2, fun ho ↦ this (hh.own q ho)⟩
    · have := (hx.rd q hq).1
      exact ⟨(hp.mapped this).2, fun ho ↦ this (hh.own q ho)⟩
    · have := (hx.st q (.inr hq)).1
      exact ⟨(hp.mapped this).2, fun ho ↦ this (hh.own q ho)⟩
    · exact hh.blk (h1 c hc) hq
  rcases hb with hb | hb | hb | hb
  · exact hm.2 hb
  · obtain ⟨h3, h4⟩ := (hx.low hr hS).1 hb
    refine hq.elim h4 fun hq ↦ hx.live_off hp (new := new) ?_ (LibcWitness.scratch_scratchRet h3)
    exact hq.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, h1 c hc, h⟩)
  · exact hn hb
  · rw [Option.isNone_iff_eq_none.mp hb] at hm; cases hm.1

/-- **The effect of a call that writes `G`**, bytes that the function may write, and hands out no block. -/
theorem Eff.inplace (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {σ σ' : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d)
    (hdf : d.df = false) {G : BitVec 64 → Prop} (hpost : RtPost x.rt Sg σ σ' G d d') (hl : σ'.live = σ.live) (hno : ∀ q, G q → ¬ σ'.own q)
    (hG : ∀ q, G q → x.St q ∨ ∃ c ∈ new, InRange c.1 c.2 q) (hdf' : d'.df = false) : Eff x new new d d' G := by
  have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ' d' :=
    hh.call hpost (fun _ h ↦ h) (fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1))
      (fun q hq ↦ (hG q hq).elim .inr fun ⟨c, hc, h⟩ ↦ .inl (hh.base c hc q h)) (fun _ h ↦ h.elim) (fun q hq ho ↦ absurd ho (hno q hq))
      (fun b ↦ by rw [hl]; exact hh.live b) hh.base hh.fresh fun _ h ↦ by cases h
  exact Eff.rt hx hr hS hh hdf hpost hh' hdf' (fun _ h ↦ h) fun _ h ↦ h

/-- **The effect of a call that only writes `W`**, bytes that the function may write, and its stack. -/
theorem Eff.pure (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) (hp : Hp x new d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem fun q ↦ scratch d Sg q ∨ W q) (hk : Kept d.dmem d'.dmem) (hsv : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r)
    (hdf : d'.df = false) (hW : ∀ q, W q → x.St q ∨ ∃ c ∈ new, InRange c.1 c.2 q) : Eff x new new d d' W := by
  obtain ⟨⟨σ, hh⟩, hd⟩ := id hp
  refine ⟨hsv, ⟨⟨σ, hh.write hx.st hs hk (fun q hq ↦ hq.elim (fun hq ↦ .inl (.inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1))) (hW q)) fun _ ht ↦ by cases ht⟩, hdf⟩,
    fun _ h ↦ h, fun q hq hn ↦ hs q fun h' ↦ h'.elim (fun h' ↦ ?_) hn⟩
  obtain ⟨h3, h4⟩ := (hx.low hr hS).1 h'
  exact hq.elim h4 fun hq ↦ hx.live_off hp hq (LibcWitness.scratch_scratchRet h3)

end

/-! ## The allocator -/

/-- A cut's alias facts. -/
abbrev AliasOk (k : Nat) (B : Cut2) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2

/-- **`malloc`'s result**: null and nothing new, or a new block. -/
@[expose] def Got (new new' : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) : Prop := (p = 0 ∧ new' = new ∧ Host.refuses) ∨ (p ≠ 0 ∧ MallocAligned n p ∧ new' = (p, n) :: new ∧ ∀ c ∈ new, c ≠ (p, n))

omit [Host] in
/-- A block that came is none of the others. -/
theorem live_cons_ne {σ : RtState} {d : DataMem} (h : LiveApart σ d) {c : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} (e : σ.live = c :: l) : ∀ y ∈ l, y ≠ c := fun y hy he ↦ by
  have h1 := h.2.1
  unfold LiveDisjoint at h1
  rw [e] at h1
  have h2 := (List.pairwise_cons.mp h1).1 y hy
  have h3 := (h.2.2 c (by rw [e]; exact List.mem_cons_self)).2.2.2.2.1
  rw [he] at h2
  unfold Apart at h2
  omega

theorem Got.sub {new new' : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} (h : Got new new' p n) : ∀ c ∈ new, c ∈ new' := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩
  · exact fun _ h ↦ h
  · exact fun _ h ↦ List.mem_cons_of_mem _ h

/-- **A call of `malloc`.** -/
theorem HAt.malloc (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i)) {Stp : MachineState → Prop} {S0 : Nat} (hlib : MallocSpec x.rt S0) (hS : S0 + x.F ≤ x.S)
    (hs : S.reg .rsp = some (.ptr 0 0)) {n : Nat} (hn : (reg st1.data .rdi).toNat = n) (h0 : 0 < n) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim [] = true) {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ (d2 : MachineData) new', Got new new' (reg d2 .rax) n → Hp x new' d2 → Same x new st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) →
      Regs x B new' (gC σ res [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res [] (A.envAt k g st.data) d2) d2 ∧ P' new' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new', HAt x k B new' (P' new') (gC σ res [] (A.envAt k g st.data) st2.data) st2) ∨ Stp st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨⟨σr, hh⟩, hdf⟩ := (h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)).1
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hh hdf
  refine h.call hx hm hpc (Qc := fun m m' ↦ (∃ σ', Allocated x.rt S0 σr σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false) (fun m hm ↦ (hlib σr m hm).mono fun _ h ↦ .inl h) ⟨c1, by omega, c2⟩ hi hok (kp := new) (fun _ h ↦ h) h.regs (W := fun _ ↦ False) (fun _ h ↦ h.elim)
    fun d2 hq ↦ ?_
  obtain ⟨⟨σ', ha⟩, hdf'⟩ := hq
  have ho := hh.malloc hx.st (by omega) ha fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)
  have hpost := ha.1
  have hlc := ha.2.1
  rw [hn] at ho
  have key : ∃ new', Got new new' (reg d2 .rax) n ∧ Heap x.rt x.σ0 x.m0 x.St x.gv new' [] σ' d2 := by
    rcases ho with ⟨e, h⟩ | ⟨e, ha, h, -⟩
    · exact ⟨new, .inl ⟨e, rfl, (hlc.resolve_right fun h ↦ h.1 e).2.2⟩, h⟩
    · refine ⟨_, .inr ⟨e, ha, rfl, fun y hy ↦ ?_⟩, h⟩
      have hl := (hlc.resolve_left fun h ↦ e h.1).2.2.2
      rw [hn] at hl
      exact live_cons_ne h.rtAt.2.1 hl y (hh.mem_live hy)
  obtain ⟨new', hg, hh'⟩ := key
  have hE : Eff x new new' st1.data d2 fun _ ↦ False := Eff.rt hx hr hS hh hdf hpost hh' hdf' (fun _ h ↦ h) hg.sub
  refine ⟨new', hE, ?_⟩
  have hl := (h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)).2
  obtain ⟨b1, b2, b3⟩ := hB d2 new' hg hE.hp fun q hq hn ↦ (hE.same q (.inr hq) id).trans (hl q hq hn)
  exact ⟨b1, b2, fun _ ↦ b3⟩

/-- **A call of `free`** of the block `c`; `new'` are the other blocks, and the cut's regions are parts of them. -/
theorem HAt.free (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i)) {Stp : MachineState → Prop} {S0 : Nat} (hlib : FreeSpec x.rt S0) (hS : S0 + x.F ≤ x.S)
    (hs : S.reg .rsp = some (.ptr 0 0)) {c : BitVec 64 × Nat} (hc : c ∈ new) (hrdi : reg st1.data .rdi = c.1) {new' : List (BitVec 64 × Nat)}
    (hnew : ∀ y, y ∈ new' ↔ y ∈ new ∧ y ≠ c) (hRk : Regs x A new' g) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim [] = true) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ d2 : MachineData, Hp x new' d2 → Same x new' st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) →
      Regs x B new' (gC σ res [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res [] (A.envAt k g st.data) d2) d2 ∧ P' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ HAt x k B new' P' (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hl⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hh hdf
  have hlv := hh.mem_live hc
  have hsub : ∀ y ∈ new', y ∈ new := fun y hy ↦ ((hnew y).mp hy).1
  have hoff : ∀ q, InRange c.1 c.2 q → (¬ x.Fr q ∧ ¬ x.Rd q) ∧ ∀ y ∈ new', ¬ InRange y.1 y.2 q := fun q hq ↦ by
    have := hx.base_off (hp1.byte hc hq).2
    exact ⟨⟨fun hf ↦ this.1 (.inl (hx.fr hf)), this.2⟩, fun y hy hq' ↦ hh.off_block (hh.mem_live (hsub y hy)) hlv ((hnew y).mp hy).2 hq' hq⟩
  refine (h.call hx hm hpc (Qc := fun m m' ↦ FreePost x.rt S0 σr c.2 m m' ∧ m'.df = false) (fun m hm ↦ (hlib σr c.2 m hm).mono fun _ h ↦ .inl h) ⟨⟨c1, .inr ?_⟩, c2⟩ hi hok (kp := new') hsub hRk (W := InRange c.1 c.2) (fun q hq ↦ ?_)
    (P' := fun n g d ↦ n = new' ∧ P' g d) fun d2 hq ↦ ?_).mono fun st2 hst ↦ hst.imp_left fun ⟨n, h⟩ ↦ ?_
  · rw [hrdi]
    have := hh.rtAt.2.1.2.2 c hlv
    exact ⟨hlv, this.1, this.2.1, fun i hi hq ↦ (hx.base_off (hp1.byte hc (inRange_lt hi)).2).1 (.inl ((hx.low hr hS).2 hq))⟩
  · obtain ⟨h1, h2⟩ := hoff q hq
    refine .inr ⟨h1.1, h1.2, fun r b n hr hb hq' ↦ ?_⟩
    rcases hRk.get r b n hr hb with ⟨-, -, -, -, hR⟩ | ⟨-, ⟨-, -, hR⟩ | ⟨y, hy, hR⟩⟩ <;> obtain ⟨j, hj, rfl⟩ := exists_off (b := (b, n)) hq'
    · exact h1.2 (hR j hj)
    · exact (hx.base_off (hp1.byte hc hq).2).1 (.inr (hR j hj))
    · exact h2 y hy (hR.in_ hj)
  · obtain ⟨⟨σ', ha, -⟩, hdf'⟩ := hq
    rw [hrdi] at ha
    obtain ⟨-, hpost, hlive⟩ := ha.resolve_left fun h ↦ (hp1.size hc).2.2.1 h.1
    have hh' := hh.free hx.st hc hpost hlive (fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)) hnew (txt' := []) fun _ h ↦ by cases h
    have hE : Eff x new' new' st1.data d2 (InRange c.1 c.2) := Eff.rt hx hr hS hh hdf hpost hh' hdf' hsub fun _ h ↦ h
    have hno : ∀ {q}, Live x new' q → ¬ InRange c.1 c.2 q := fun hq hc' ↦ by
      obtain ⟨h1, h2⟩ := hoff _ hc'
      rcases hq with hq | hq | ⟨y, hy, hq⟩
      · exact h1.2 hq
      · exact (hx.base_off (hp1.byte hc hc').2).1 (.inr hq)
      · exact h2 y hy hq
    obtain ⟨b1, b2, b3⟩ := hB d2 hE.hp fun q hq hn ↦ (hE.same q (.inr hq) (hno hq)).trans
      (hl q (hq.imp_right (Or.imp_right fun ⟨y, hy, h⟩ ↦ ⟨y, hsub y hy, h⟩)) hn)
    exact ⟨new', hE, b1, b2, fun _ ↦ ⟨rfl, b3⟩⟩
  · obtain ⟨rfl, h'⟩ := h.p
    exact { h with p := h' }

end

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
