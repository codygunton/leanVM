module

public import ProverX64V3Clmul.Whir.Project.Walk
public import ProverAsm.Runtime.X64.ClaimEnds

/-!
# The walk of a claim that allocates: its calls

- `Eff`, `Back`: a callee's effect on the function's memory, and the state at its return. It keeps the blocks `kp`; of the bytes that the function may read, it changes only those of `W`.
- `HAt.ret`: a walk's leaf at a call, and the next cut at the callee's return.
- `HAt.malloc`, `HAt.free`: the calls of the allocator, each the end of a segment of the claim. `HAt.memset`, `HAt.memcpy`: steps inside a segment. `HAt.null`: the stop after a refused allocation.
- `Good`, `HAt.to`: an edge from the next cut's facts.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off apart_of)

@[expose] public section

/-- The part of the frame above the slot of the callees' return address. -/
def Fx.Bd (x : Fx) (q : BitVec 64) : Prop := (rspOf x.m0).toNat - x.F + 8 ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat

/-- **A callee's effect**: it keeps the blocks `kp` and leaves `new'`; of the frame and of the live bytes it changes those of `W`. -/
structure Eff [Host] (x : Fx) (kp new' : List (BitVec 64 × Nat)) (d d' : MachineData) (W : BitVec 64 → Prop) : Prop where
  saved : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r
  hp : Hp x new' d'
  keep : ∀ c ∈ kp, c ∈ new'
  same : ∀ q, x.Fr q ∨ Live x kp q → ¬ W q → d'.dmem.get? q = d.dmem.get? q

/-- **The state at a callee's return.** -/
structure Back [Host] (x : Fx) (kp new' : List (BitVec 64 × Nat)) (st st' : MachineState) (W : BitVec 64 → Prop) : Prop where
  pc : st'.pc = retOf st.data
  rsp : rspOf st'.data = rspOf st.data + 8#64
  eff : Eff x kp new' st.data st'.data W

/-- **The check of a call**: the walk before it writes the frame and `lim`; the callee writes the ranges `clim` of the cut. -/
def callC (F : Nat) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2) (S : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 σ res [] A B B.rs.length S ((0, 0, F) :: lim) clim [] && covered σ (exOf res []) A B (0, 0, F) &&
    (lim.all fun q ↦ A.born.contains q.1 && Nat.ble q.2.2 (sizeAt A.toCut q.1)) &&
    clim.all fun q ↦ (Nat.beq q.1 0 && Nat.ble q.2.2 F) || (A.born.contains q.1 && Nat.ble q.2.2 (sizeAt A.toCut q.1))

/-- A cut's alias facts. -/
abbrev AliasOk [Host] (k : Nat) (B : Cut2) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2

/-- **The facts `F` of cut `B` give its regions and its aliases.** -/
def Good [Host] (x : Fx) (k : Nat) (B : Cut2) (new : List (BitVec 64 × Nat)) (F : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g d, F g d → Hp x new d → Regs x B new g ∧ AliasOk k B g d

/-- **The bytes that a callee leaves**: of the frame and of the live bytes all but `W`. -/
def Left [Host] (x : Fx) (kp : List (BitVec 64 × Nat)) (d d' : DataMem) (W : BitVec 64 → Prop) : Prop := ∀ q, x.Fr q ∨ Live x kp q → ¬ W q → d'.get? q = d.get? q

/-- **`malloc`'s result**: null and nothing new, or a new block. -/
def Got (new new' : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) : Prop := (p = 0 ∧ new' = new) ∨ (p ≠ 0 ∧ MallocAligned n p ∧ new' = (p, n) :: new)

end

public section

theorem allOf_get {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ a ∈ l, P a
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hm => allOf_get h.2 _ hm

/-- A part of a region. -/
theorem In.part {X : BitVec 64 → Prop} {b : BitVec 64} {n o k : Nat} (h : In X b n) (hk : o + k ≤ n) (h0 : 0 < k) : In X (b + BitVec.ofNat 64 o) k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h0, fun i hi ↦ by rw [shift_add]; exact h3 _ (by omega)⟩
  unfold NoWrap at h1 ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem In.noWrap {X : BitVec 64 → Prop} {b : BitVec 64} {n : Nat} (h : In X b n) : NoWrap b n := h.1

/-- A part of a block of the function's. -/
theorem Bl.part {new : List (BitVec 64 × Nat)} {c : BitVec 64 × Nat} (hc : c ∈ new) {o n : Nat} (h : o + n ≤ c.2) (h0 : 0 < n) : Bl new (c.1 + BitVec.ofNat 64 o) n :=
  ⟨c, hc, o, rfl, h, h0⟩

/-- **The regions of a cut of this shape**, each by its fact. -/
theorem Shape.good [Host] {x : Fx} {new : List (BitVec 64 × Nat)} {d : MachineData} {L : Lay} {rd rb ow : List (Nat × Nat)} {B : Cut2} {g : Nat → BitVec 64}
    (hs : Shape L rd rb ow B) (hF : L.F = x.F) (hal : ∀ o ∈ L.al, (o + 8) % 16 = 0)
    (hcal : ∀ p ∈ L.cal, 0 < p.1 ∧ p.2 < 64 ∧ ∃ q, L.ro[p.1 - 1]? = some q ∧ (g q.1).toNat % 2 ^ p.2 = 0) (hx : Ok x) (hp : Hp x new d) (h1 : AllOf (fun p ↦ In x.Rd (g p.1) p.2) (L.ro ++ rd))
    (h2 : AllOf (fun p ↦ Bl new (g p.1) p.2) rb) (h3 : AllOf (fun p ↦ In x.Wr (g p.1) p.2 ∨ Bl new (g p.1) p.2) ow)
    (h4 : ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) (h5 : AllOf (fun p ↦ AllOf (fun p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) rb) ow) : Regs x B new g :=
  hs.regs hF hal hcal hx hp (allOf_get h1) (allOf_get h2) (allOf_get h3) h4 fun p hp p' hp' ↦ allOf_get (allOf_get h5 p hp) p' hp'

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new new' kp : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 st2 st' : MachineState}

theorem gC_low {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} (h : σ.all (fun q ↦ decide (18 ≤ q.1)) = true)
    (hr : (exOf res []).all (fun j ↦ decide (18 ≤ j)) = true) (E : Env) (d : MachineData) {j : Nat} (hj : j < 18) : gC σ res [] E d j = E.vars j := by
  have hn : (exOf res []).contains j = false := by
    rw [List.contains_eq_mem, decide_eq_false_iff_not]
    intro hm
    have := List.all_eq_true.mp hr j hm
    simp only [decide_eq_true_eq] at this
    omega
  rw [gC_gok σ res [] E d j hn]
  exact ChunkWalk.gOf_low (N := 18) (by simpa only [Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] using h) E hj

/-- The cut's regions are parts of the blocks `kp`, and what the callee writes of them is in the ranges `clim`. -/
theorem HAt.retAt (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hra : retOf st1.data = Host.addrOf (k + i)) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim clim : List (Nat × Nat × Nat)}
    (hok : callC x.F σ res A B S lim clim = true) (hkp : ∀ c ∈ kp, c ∈ new) (hRk : Regs x A kp g) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → InLim (A.envAt k g st.data) clim q ∨ (¬ x.Fr q ∧ ¬ x.Rd q ∧ ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q))
    (hb : Back x kp new' st1 st2 W) (hG : Good x k B new' P')
    (hP : Hp x new' st2.data → Same x kp st.data.dmem st2.data.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ W q) →
      Left x kp st1.data.dmem st2.data.dmem W → P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    HAt x k B new' P' (gC σ res [] (A.envAt k g st.data) st2.data) st2 := by
  simp only [callC, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have h1' := h1
  simp only [callOk2, Bool.and_eq_true] at h1'
  have hlow := h1'.1.1.1.1.1.1.1.1.1.1.1
  have hlow' := h1'.1.1.1.1.1.1.1.1.1.1.2
  have hwr := h1'.1.1.1.1.2
  obtain ⟨hp1, hs1⟩ := h.leaf hx hm hwr h3
  obtain ⟨hpc, hsp, hE⟩ := hb
  have hWb : ∀ {q}, (x.Wr q ∨ ∃ c ∈ kp, InRange c.1 c.2 q) → x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q := fun hq ↦ hq.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, hkp c hc, h⟩
  have hlk : ∀ {q}, Live x kp q → Live x new q := fun hq ↦ hq.imp_right hWb
  have hRfr := hRk.fr
  have hP2 := hP hE.hp (fun q hl hn ↦ (hE.same q (.inr hl) fun h' ↦ hn (.inr h')).trans (hs1 q (hlk hl) fun h' ↦ hn (.inl h'))) hE.same
  obtain ⟨hR', hal⟩ := hG _ _ hP2 hE.hp
  refine ⟨At2.call_result (Qc := fun _ d ↦ d = st2.data) h.at2 hm hi h1 (H' := noH) (P' := fun _ _ ↦ True)
    (Rc := fun q ↦ ¬ (x.Fr q ∨ Live x kp q) ∨ (W q ∧ ¬ x.Fr q ∧ ¬ x.Rd q ∧ ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q))
    (hpc.trans hra) hsp rfl (fun s2 hq ↦ ?_), hE.hp, hR', hP2⟩
  rw [hq]
  have hf : Fixed x.m0 x.F (gC σ res [] (A.envAt k g st.data) st2.data) := h.at2.fixed.of_low fun j hj ↦ gC_low hlow hlow' _ _ hj
  refine ⟨⟨fun q hq ↦ ?_, fun q hq ↦ .inl ?_, fun r b n hb i hi hc ↦ ?_, fun q hq hm ↦ ?_, hE.saved⟩, fun _ hc ↦ absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _), hal,
    hR'.bounds hx hf, fun q hq ↦ ?_, trivial⟩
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
    exact hE.hp.mapped hx (hq'.imp_right fun hq' ↦ hq'.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, hE.keep c hc, h⟩))
  · have hcov : ∀ {q}, InLim (A.envAt k g st.data) [(0, 0, x.F)] q → InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) B.dirty q := fun hq ↦
      covered_all (gC_gok σ res [] _ st2.data) (by simp [h2]) hq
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

/-- **A walk's leaf at the cut `B`**, from `B`'s facts. -/
theorem HAt.to (h : HAt x k A new P g st) (hx : Ok x) (hG : Good x k B new P') {F : Nat} (hF : x.F = F) {S : SState} {cs : List (SBool × Bool)}
    (hl : (⟨cs, S, .at B.i⟩ : Leaf).Holds (A.envAt k g st.data) k st') {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeC F σ A B S lim = true)
    (hP : Hp x new st'.data → Same x new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    HAt x k B new P' (gOf σ (A.envAt k g st.data)) st' := by
  subst hF
  obtain ⟨h1, h2, h3, h4, h5⟩ := edgeC_spec hok
  obtain ⟨hp, hs⟩ := h.leaf hx hl.1 h4 h3
  obtain ⟨hR, ha⟩ := hG _ _ (hP hp hs) hp
  exact h.edge hx hl.1 hl.2.2 hok (fun _ ↦ hR) ha hP

/-- **The bytes that a leaf wrote.** -/
theorem HAt.wrote {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {r o sz : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (ho : o + 8 ≤ sz)
    {v : Sym} (hf : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    ∀ i < 8, st'.data.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf (v.eval (A.envAt k g st.data)) i) := fun i hi ↦ by
  rw [hm.mem r b sz hb (o + i) (by omega), memByte, hf i hi]

/-- **A word that a leaf wrote.** -/
theorem HAt.wroteW {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {r o sz : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (ho : o + 8 ≤ sz)
    {v : Sym} (hf : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) : WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat :=
  ChunkWalk.wordAt_of_bytes fun i hi ↦ by rw [shift_add]; exact HAt.wrote hm hb ho hf i hi

section
variable {d d' : MachineData} {Sg : Nat}

theorem Ok.low (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S1) {q : BitVec 64} :
    (scratch d Sg q → scratch x.m0 x.S1 q ∧ ¬ x.Fr q) ∧ (scratchRet d Sg q → scratchRet x.m0 x.S1 q) := by
  have h1 := hx.rsp
  have e1 : (rspOf d).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
  have e2 : (rspOf d - BitVec.ofNat 64 Sg).toNat = (rspOf x.m0).toNat - x.F - Sg := by rw [toNat_sub (by omega), e1]
  rw [hx.scr, hx.scrR]
  unfold scratch scratchRet Fx.Fr
  rw [inRange_iff (by rw [e2]; omega), inRange_iff (by rw [e2]; omega), e2]
  have := hx.fal
  omega

/-- **The callee's stack**, at a call at the frame's end. -/
theorem Ok.callee (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S1) (hp : Hp x new d) : StackOk d Sg ∧ CallRule d := by
  have h1 := hx.rsp
  have e1 : (rspOf d).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
  refine ⟨⟨by omega, by omega, fun i hi ↦ hp.stk _ ((hx.low hr hS).2 (inRange_lt hi))⟩, ?_, hp.df⟩
  have := hx.al; have := hx.fal
  omega

/-- **The memory after a call of the allocator**, which keeps the blocks `kp`. -/
theorem Eff.alloc (hx : Ok x) (hp : Hp x new st.data) (hr : rspOf st.data = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S1) (hk : kp.Sublist new)
    (h : CallBack x.c.S Sg x.c.R x.c.W x.c.mc (kp ++ x.old) (fun _ ↦ False) st st') : Back x kp kp st st' (fun _ ↦ False) := by
  have rl : ∀ {q}, AllocRd x.c.S x.c.R x.c.W x.c.mc x.old q → AllocRd x.c.S x.c.R x.c.W x.c.mc (kp ++ x.old) q := fun h ↦
    h.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_append_right _ hb, h⟩)))
  have rb : ∀ {q}, (∃ c ∈ kp, InRange c.1 c.2 q) → AllocRd x.c.S x.c.R x.c.W x.c.mc (kp ++ x.old) q := fun ⟨c, hc, h⟩ ↦
    .inr (.inr (.inr (.inr ⟨c, List.mem_append_left _ hc, h⟩)))
  have rw : ∀ {q}, x.Wr q → AllocRd x.c.S x.c.R x.c.W x.c.mc (kp ++ x.old) q := fun hq ↦ (hx.wr _ hq).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  have rs : ∀ {q}, scratchRet x.m0 x.S1 q → AllocRd x.c.S x.c.R x.c.W x.c.mc (kp ++ x.old) q := fun hq ↦ .inr (.inr (.inl (hx.sub _ hq)))
  have ns : ∀ {q}, ¬ scratchRet x.m0 x.S1 q → ¬ scratch st.data Sg q := fun hn hs ↦ hn (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hs).1)
  refine ⟨h.pc, h.rsp, h.regs, ⟨h.df, fun q hq ↦ h.mapped q (rs hq) (hp.stk q hq), fun q hq ↦ h.mapped q (rw hq) (hp.wr q hq),
    fun q hq h1 h2 ↦ (h.mem q (rl hq) (ns h1) id).trans (hp.kp q hq h1 h2), fun c hc ↦ ?_, hp.sep.sublist hk⟩, fun _ h ↦ h, fun q hq _ ↦ h.mem q ?_ ?_ id⟩
  · have hb := hp.blk c (hk.subset hc)
    exact { hb with map := fun i hi ↦ h.mapped _ (rb ⟨c, hc, inRange_lt hi⟩) (hb.map i hi) }
  · rcases hq with hq | (hq | hq) | hq | hq
    · exact rs (hx.fr hq)
    · exact .inl hq
    · exact .inr (.inr (.inr (.inl hq)))
    · exact rw hq
    · exact rb hq
  · rcases hq with hq | hq
    · exact fun hs ↦ ((hx.low hr hS).1 hs).2 hq
    · exact ns (hx.live_off hp (hq.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, hk.subset hc, h⟩)))

/-- **A new block** among the function's. -/
theorem Hp.cons (hp : Hp x new d) {p : BitVec 64} {n : Nat} (h : NewBlock x.c.S x.c.R x.c.W x.c.mc (new ++ x.old) d.dmem p n) : Hp x ((p, n) :: new) d := by
  refine { hp with blk := fun c hc ↦ ?_, sep := List.pairwise_cons.mpr ⟨fun c hc q hq hq' ↦ h.off q hq (.inr (.inr (.inr (.inr ⟨c, List.mem_append_left _ hc, hq'⟩)))), hp.sep⟩ }
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨h.pos, h.size.trans (by decide), h.ne, h.top, h.mapped, fun q hq hq' ↦ h.off q hq
      (hq'.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_append_right _ hb, h⟩))))⟩
  · exact hp.blk c hc

/-- **The effect of a call that writes `W`**, bytes that the function may write, and its stack. -/
theorem Eff.pure (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S1) (hp : Hp x new d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem fun q ↦ scratch d Sg q ∨ W q) (hk : Kept d.dmem d'.dmem) (hsv : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r)
    (hdf : d'.df = false) (hW : ∀ q, W q → x.Bd q ∨ x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q) : Eff x new new d d' W := by
  have h1 := hx.rsp
  refine ⟨hsv, ⟨hdf, fun q hq ↦ hk q (hp.stk q hq), fun q hq ↦ hk q (hp.wr q hq), fun q hq h1 h2 ↦ (hs q fun h' ↦ ?_).trans (hp.kp q hq h1 h2),
    fun c hc ↦ { hp.blk c hc with map := fun i hi ↦ hk _ ((hp.blk c hc).map i hi) }, hp.sep⟩, fun _ h ↦ h, fun q hq hn ↦ hs q fun h' ↦ h'.elim (fun h' ↦ ?_) hn⟩
  · rcases h' with h' | h'
    · exact h1 (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 h').1)
    · rcases hW q h' with h' | h' | ⟨c, hc, h'⟩
      · exact h1 ((hx.scrR q).2 (by have := hx.room; unfold Fx.Bd at h'; omega))
      · exact h2 h'
      · exact (hp.byte hc h').2 hq
  · obtain ⟨h3, h4⟩ := (hx.low hr hS).1 h'
    exact hq.elim h4 fun hq ↦ hx.live_off hp hq (LibcWitness.scratch_scratchRet h3)

end

/-! ## The allocator -/

/-- **A call of `malloc`** ends a segment; the claim goes on at the next cut, with the new block or with a null answer. -/
theorem HAt.malloc (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i)) (hS : x.c.rt.budget + x.F ≤ x.S1) (hs : S.reg .rsp = some (.ptr 0 0)) {n : Nat}
    (hn : (reg st1.data .rdi).toNat = n) (h0 : 0 < n) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : callC x.F σ res A B S lim [] = true) {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} (hG : ∀ new', Good x k B new' (P' new'))
    (hP : ∀ (d2 : MachineData) new', Got new new' (reg d2 .rax) n → (reg d2 .rax = 0 → Host.refuses) → Hp x new' d2 → Same x new st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) →
      Left x new st1.data.dmem d2.dmem (fun _ ↦ False) → P' new' (gC σ res [] (A.envAt k g st.data) d2) d2) {G : List (BitVec 64 × Nat) → MachineState → Prop}
    (hc : ∀ new' st2, HAt x k B new' (P' new') (gC σ res [] (A.envAt k g st.data) st2.data) st2 → G (new' ++ x.old) st2) :
    AllocCall x.c.rt x.c.S x.c.tb x.c.R x.c.W x.c.mc (new ++ x.old) st1 G := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, -⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hp1
  refine .malloc (S' := x.c.rt.budget) ⟨Nat.le_refl _, c1, fun q hq ↦ hx.sub q ((hx.low hr hS).2 hq), c2⟩ hpc.1 (by omega) fun st2 bs' hb hb' ↦ ?_
  have hE := Eff.alloc hx hp1 hr hS (List.Sublist.refl new) hb
  rw [hn] at hb'
  have key : ∃ new', bs' = new' ++ x.old ∧ Got new new' (reg st2.data .rax) n ∧ (reg st2.data .rax = 0 → Host.refuses) ∧ Hp x new' st2.data := by
    rcases hb' with ⟨e, rfl, hr⟩ | ⟨e, ha, rfl⟩
    · exact ⟨new, rfl, .inl ⟨e, rfl⟩, fun _ ↦ hr, hE.eff.hp⟩
    · exact ⟨_, rfl, .inr ⟨e.ne, ha, rfl⟩, fun h0 ↦ absurd h0 e.ne, hE.eff.hp.cons e⟩
  obtain ⟨new', rfl, hg, hrf, hp2⟩ := key
  have hsub : ∀ c ∈ new, c ∈ new' := by
    rcases hg with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · exact fun _ h ↦ h
    · exact fun _ h ↦ List.mem_cons_of_mem _ h
  exact hc _ _ (h.retAt hx hm hpc.2 hi hok (fun _ h ↦ h) h.regs (W := fun _ ↦ False) (fun _ h ↦ h.elim) ⟨hE.pc, hE.rsp, hE.eff.saved, hp2, hsub, hE.eff.same⟩ (hG new')
    fun hp hs hl ↦ hP _ _ hg hrf hp (fun q hq hn ↦ hs q hq fun h' ↦ h'.elim hn id) hl)

/-- **A call of `free`** of the block `c` ends a segment. The cut's regions are parts of the other blocks. -/
theorem HAt.free (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i)) (hS : x.c.rt.budget + x.F ≤ x.S1) (hs : S.reg .rsp = some (.ptr 0 0)) {c : BitVec 64 × Nat}
    (hc : c ∈ new) (hrdi : reg st1.data .rdi = c.1) (hRk : Regs x A (new.erase c) g) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim [] = true) (hG : Good x k B (new.erase c) P')
    (hP : ∀ d2 : MachineData, Hp x (new.erase c) d2 → Same x (new.erase c) st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) →
      Left x (new.erase c) st1.data.dmem d2.dmem (fun _ ↦ False) → P' (gC σ res [] (A.envAt k g st.data) d2) d2) {G : List (BitVec 64 × Nat) → MachineState → Prop}
    (hc' : ∀ st2, HAt x k B (new.erase c) P' (gC σ res [] (A.envAt k g st.data) st2.data) st2 → G (new.erase c ++ x.old) st2) :
    AllocCall x.c.rt x.c.S x.c.tb x.c.R x.c.W x.c.mc (new ++ x.old) st1 G := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, -⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hp1
  refine .free (S' := x.c.rt.budget) (b := c) ⟨Nat.le_refl _, c1, fun q hq ↦ hx.sub q ((hx.low hr hS).2 hq), c2⟩ hpc.1 (List.mem_append_left _ hc) hrdi fun st2 hb ↦ ?_
  rw [List.erase_append_left _ hc] at hb ⊢
  have hE := Eff.alloc hx hp1 hr hS List.erase_sublist hb
  exact hc' _ (h.retAt hx hm hpc.2 hi hok (fun _ h ↦ List.mem_of_mem_erase h) hRk (W := fun _ ↦ False) (fun _ h ↦ h.elim) hE hG
    fun hp hs hl ↦ hP _ hp (fun q hq hn ↦ hs q hq fun h' ↦ h'.elim hn id) hl)

/-- **A refused allocation**: from the cut at the call's return, the code runs to the exit that the call names. -/
theorem HAt.null (h : HAt x k A new P g st) (hx : Ok x) {code : List Directive} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hrun : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {calls : List LibSite} {s : LibSite}
    (hs : s ∈ calls) (hpc : Host.addrOf (k + A.i) = s.ret) (h0 : s.fails (reg st.data .rax)) (href : Host.refuses)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → s.exit st') lv) : Eventually (x.c.tr (new ++ x.old)) (ClaimNull calls) st :=
  (ClaimNull.of_run hs (h.at2.pc.trans hpc) h0 href (At2.walkR (fun _ _ h ↦ .single h) hp h.at2 (h.regs.within hx h.at2.fixed) hrun hret
    (ChunkWalk.allOf_of fun lf hlf st' hst ↦ .done _ (allOf_get cont lf hlf st' hst)))).of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp h)

/-! ## The C library's memory functions -/

/-- **What `memset` and `memcpy` ask** of the stack and the destination. -/
theorem HAt.dst (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hS : x.c.rt.budget + x.F ≤ x.S1)
    (hs : S.reg .rsp = some (.ptr 0 0)) (hp1 : Hp x new st1.data) {dst : BitVec 64} {n : Nat} (h0 : 0 < n)
    (hd : ∀ q, InRange dst n q → x.Bd q ∨ x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q) :
    Mapped st1.data.dmem dst n ∧ Apart dst n (rspOf st1.data) 8 ∧ (∀ q, InRange dst n q → ¬ scratch st1.data x.c.rt.budget q) ∧
      (∀ q, InRange dst n q ∨ scratch st1.data x.c.rt.budget q → AllocWr x.c.S x.c.W x.c.mc (new ++ x.old) q) := by
  have hr := h.rsp hm hs
  have h1 := hx.rsp
  have h2 := hx.room
  have bd : ∀ {q}, x.Bd q → scratchRet x.m0 x.S1 q := fun hq ↦ (hx.scrR _).2 (by unfold Fx.Bd at hq; omega)
  have lo : ∀ {q}, InRange (rspOf st1.data) 8 q → scratchRet x.m0 x.S1 q ∧ ¬ x.Bd q := fun {q} hq ↦ by
    have e1 : (rspOf st1.data).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
    rw [inRange_iff (by omega), e1] at hq
    refine ⟨(hx.scrR _).2 (by omega), ?_⟩
    unfold Fx.Bd; omega
  have e1 : (rspOf st1.data).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
  have off : ∀ q, InRange dst n q → ∀ {X : BitVec 64 → Prop}, (∀ q, X q → scratchRet x.m0 x.S1 q ∧ ¬ x.Bd q) → ¬ X q := fun q hq X hX hxq ↦ by
    obtain ⟨h3, h4⟩ := hX q hxq
    rcases hd q hq with h' | h' | ⟨c, hc, h'⟩
    · exact h4 h'
    · exact hx.wrS q h' h3
    · exact (hx.blk_off (hp1.byte hc h').2).1 h3
  refine ⟨fun i hi ↦ ?_, apart_of h0 (by decide) fun i hi j hj e ↦ off _ (inRange_lt hi) (fun _ h ↦ lo h) (e ▸ inRange_lt hj), fun q hq ↦ off q hq fun q hs ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hd _ (inRange_lt hi) with h' | h' | ⟨c, hc, h'⟩
    · exact hp1.stk _ (bd h')
    · exact hp1.wr _ h'
    · exact (hp1.byte hc h').1
  · have := (hx.low hr hS).1 hs
    refine ⟨LibcWitness.scratch_scratchRet this.1, fun hb ↦ this.2 ?_⟩
    unfold Fx.Bd at hb; unfold Fx.Fr; omega
  · rcases hq with hq | hq
    · rcases hd q hq with h' | h' | ⟨c, hc, h'⟩
      · exact .inr (.inl (hx.sub _ (bd h')))
      · exact (hx.wr q h').elim .inl fun h ↦ .inr (.inl h)
      · exact .inr (.inr ⟨c, List.mem_append_left _ hc, h'⟩)
    · exact .inr (.inl (hx.sub _ (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)))

/-- **A call of `memset`** inside a segment. -/
theorem HAt.memset (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memset" i)) (hS : x.c.rt.budget + x.F ≤ x.S1) (hs : S.reg .rsp = some (.ptr 0 0)) {dst : BitVec 64} {n : Nat}
    (e1 : reg st1.data .rdi = dst) (e3 : (reg st1.data .rdx).toNat = n) (hdw : NoWrap dst n) (h0 : 0 < n)
    (hd : ∀ q, InRange dst n q → x.Bd q ∨ x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {lim clim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim clim = true)
    (hW : ∀ q, InRange dst n q → InLim (A.envAt k g st.data) clim q ∨ (¬ x.Fr q ∧ ¬ x.Rd q ∧ ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q))
    (hG : Good x k B new P')
    (hP : ∀ d2 : MachineData, Hp x new d2 → Same x new st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ InRange dst n q) →
      Left x new st1.data.dmem d2.dmem (InRange dst n) → (∀ i < n, d2.dmem.get? (dst + BitVec.ofNat 64 i) = some (UInt8.ofNat (reg st1.data .rsi).toNat)) → P' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually (x.c.tr (new ++ x.old)) (fun st2 ↦ HAt x k B new P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, -⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hp1
  obtain ⟨c0, -⟩ := hx.callee (Sg := 0) hr (by omega) hp1
  obtain ⟨d1, d2, d3, d4⟩ := h.dst hx hm hS hs hp1 h0 hd
  obtain ⟨hpc1, hra⟩ := hpc
  obtain ⟨m1, pc1⟩ := st1
  simp only at hpc1 e1 e3 d1 d2 d3 d4 hp1 hr c1 c2 c0
  subst hpc1
  refine .step _ (RetOf (fun m m' ↦ UpToScratch x.c.rt.budget MemsetPost m m' ∧ m'.df = false) m1) (.inr (.inr (.inr (.inl ⟨x.c.rt.budget, Nat.le_refl _, rfl,
    ⟨c0, by rw [e1, e3]; exact d1, by rw [e1, e3]; exact hdw, by rw [e1, e3]; exact d2⟩, c1, .loose c2,
    fun q hq ↦ .inr (.inr (.inl (hx.sub _ ((hx.low hr hS).2 hq)))), by simp only [e1, e3]; exact d4, fun _ h ↦ h⟩)))) fun st2 ⟨hpc2, hsp2, hq2⟩ ↦ .done _ ?_
  obtain ⟨⟨⟨d, ⟨-, hby, hso, hsaved⟩, hsc⟩, hkept⟩, hdf⟩ := hq2
  rw [e1, e3] at hby hso
  have hE : Eff x new new m1 st2.data (InRange dst n) := Eff.pure hx hr hS hp1
    (fun q hq ↦ (hsc q fun hs ↦ hq (.inl hs)).trans (hso q fun ho ↦ hq (.inr ho))) hkept hsaved.1 hdf hd
  exact h.retAt hx hm hra hi hok (fun _ h ↦ h) h.regs hW ⟨hpc2, hsp2, hE⟩ hG fun hp hs hl ↦ hP _ hp hs hl fun i hi ↦ by
    have := hby i (by simpa using hi)
    rw [hsc _ (d3 _ (inRange_lt hi)), this, List.getElem_replicate]

/-- **A call of `memcpy`** inside a segment. -/
theorem HAt.memcpy (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hS : x.c.rt.budget + x.F ≤ x.S1) (hs : S.reg .rsp = some (.ptr 0 0)) {dst src : BitVec 64} {n : Nat}
    (e1 : reg st1.data .rdi = dst) (e2 : reg st1.data .rsi = src) (e3 : (reg st1.data .rdx).toNat = n) (hdw : NoWrap dst n) (hsw : NoWrap src n) (h0 : 0 < n)
    (hd : ∀ q, InRange dst n q → x.Bd q ∨ x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q) (hsr : ∀ q, InRange src n q → x.Fr q ∨ Live x new q) (hap : Apart dst n src n)
    (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim clim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim clim = true)
    (hW : ∀ q, InRange dst n q → InLim (A.envAt k g st.data) clim q ∨ (¬ x.Fr q ∧ ¬ x.Rd q ∧ ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q))
    (hG : Good x k B new P')
    (hP : ∀ d2 : MachineData, Hp x new d2 → Same x new st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ InRange dst n q) →
      Left x new st1.data.dmem d2.dmem (InRange dst n) → (∀ i < n, d2.dmem.get? (dst + BitVec.ofNat 64 i) = st1.data.dmem.get? (src + BitVec.ofNat 64 i)) → P' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually (x.c.tr (new ++ x.old)) (fun st2 ↦ HAt x k B new P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, -⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hp1
  obtain ⟨c0, -⟩ := hx.callee (Sg := 0) hr (by omega) hp1
  obtain ⟨d1, d2, d3, d4⟩ := h.dst hx hm hS hs hp1 h0 hd
  obtain ⟨hpc1, hra⟩ := hpc
  obtain ⟨m1, pc1⟩ := st1
  simp only at hpc1 e1 e2 e3 d1 d2 d3 d4 hp1 hr c1 c2 c0
  subst hpc1
  have sm : Mapped m1.dmem src n := fun i hi ↦ hp1.mapped hx (hsr _ (inRange_lt hi))
  refine .step _ (RetOf (fun m m' ↦ UpToScratch x.c.rt.budget MemcpyPost m m' ∧ m'.df = false) m1) (.inr (.inl ⟨x.c.rt.budget, Nat.le_refl _, rfl,
    ⟨c0, by rw [e1, e3]; exact d1, by rw [e2, e3]; exact sm, by rw [e1, e3]; exact hdw, by rw [e2, e3]; exact hsw, by rw [e1, e2, e3]; exact hap, by rw [e1, e3]; exact d2⟩, c1, .loose c2,
    fun q hq ↦ ?_, by simp only [e1, e3]; exact d4, fun _ h ↦ h⟩)) fun st2 ⟨hpc2, hsp2, hq2⟩ ↦ .done _ ?_
  · rcases hq with hq | hq
    · simp only [e2, e3] at hq
      rcases hsr q hq with h' | (h' | h') | h' | ⟨c, hc, h'⟩
      · exact .inr (.inr (.inl (hx.sub _ (hx.fr h'))))
      · exact .inl h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact (hx.wr q h').elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr ⟨c, List.mem_append_left _ hc, h'⟩)))
    · exact .inr (.inr (.inl (hx.sub _ ((hx.low hr hS).2 hq))))
  obtain ⟨⟨⟨d, ⟨-, hby, hso, hsaved⟩, hsc⟩, hkept⟩, hdf⟩ := hq2
  rw [e1, e2, e3] at hby
  rw [e1, e3] at hso
  have hE : Eff x new new m1 st2.data (InRange dst n) := Eff.pure hx hr hS hp1
    (fun q hq ↦ (hsc q fun hs ↦ hq (.inl hs)).trans (hso q fun ho ↦ hq (.inr ho))) hkept hsaved.1 hdf hd
  exact h.retAt hx hm hra hi hok (fun _ h ↦ h) h.regs hW ⟨hpc2, hsp2, hE⟩ hG fun hp hs hl ↦ hP _ hp hs hl fun i hi ↦ by
    have hln : (NativeRustcX64.bytesOf m1.dmem src n).length = n := by simp [NativeRustcX64.bytesOf]
    have := hby i (by rw [hln]; exact hi)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (sm i hi)
    rw [hsc _ (d3 _ (inRange_lt hi)), this]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hb]; rfl

end

end

end ProverX64V3Clmul.Whir.Project.Walk
