module

public import ProverAsm.Whir.Open.Calls.Body
public import ProverAsm.Whir.Open.Calls.Extend
public import ProverAsm.Whir.Open.Terms.Edit
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The opening with its terms half built

- `Built`: the cut's facts with the terms `T` at 5248 and the lanes' factors `F` at 11864, and some more blocks, `x`, that the body took. The cuts from 2532 to 3438 are of this form.
- `Built.quiet`: after a piece that leaves the terms and the factors. `Built.sub`, `Built.add`: fewer and more words.
- `built_walk`: a walk from such a state that writes the frame and held blocks. `Built.leaf`, `leaf_call`: the state at a leaf.
- `Built.gamma`: an element of `gamma`, as a region of a template.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The cut's facts with the terms `T` and the lanes' factors `F`**, and the body's other blocks `x`. -/
structure Built [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (x : List (BitVec 64 × Nat)) (Te : Model.Whir.StackOpen.Terms) (F : List E) (more : List (Nat × Nat)) (m : MachineData) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw (x ++ builtBlocks m0 m Te.patterns.length Te.rings.length) more
  terms : TermsAt m.dmem (ofr m0 5248) Te
  lanes : VecEOf m.dmem (ofr m0 11864) F

/-- The ranges `L` are clear of what each cut keeps in the frame. -/
def keepsAll (L : List (Nat × Nat)) : Bool := fixedWords.all (fun o ↦ clear L o) && clear L 5248 136 && clear L 11864 24

/-- The ranges `L` are clear of the words `ws`. -/
def keepsWords (L : List (Nat × Nat)) (ws : List (Nat × Nat)) : Bool := ws.all fun w ↦ clear L w.1 && Nat.ble (w.1 + 8) (openFrame + 24)

/-- A walk's ranges: of the frame, below the saved registers, only. -/
def frameOnly (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) openFrame

/-- A walk's ranges: of the frame, below the saved registers, and of regions in the blocks `wr`. -/
def WritesIn (A : Cut2) (g : Nat → BitVec 64) (wr : List (BitVec 64 × Nat)) (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ openFrame) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∃ b' ∈ wr, ∀ q, InRange b n q → InRange b'.1 b'.2 q)

/-- **What a leaf of a walk that writes the blocks `wr` keeps**: from a check of its ranges, the cut's facts and what stays. -/
def LeafKeeps [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (own wr : List (BitVec 64 × Nat)) (A : Cut2) (g : Nat → BitVec 64) (lf : Leaf) (m m' : MachineData) : Prop :=
  ∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = openFrame + 8 → writesWithin lf.S lim = true → WritesIn A g wr lim →
    CallKept rt S σ T pool wp tb cell sc f' (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m' ∧ Same m0 a.ps (frOf lim) (own.filter (· ∉ wr)) m.dmem m'.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → m'.dmem.get? q = m.dmem.get? q

end

public section

theorem ofr_off (m0 : MachineData) (o k : Nat) : off (ofr m0 o) k = ofr m0 (o + k) := by
  unfold ofr off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own own' x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' : List (Nat × Nat)} {L : List (Nat × Nat)}
  {s0 st : MachineState}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

theorem Built.sub (h : Built' σ' own x Te F more m) (hs : ∀ w ∈ more', w ∈ more) : Built' σ' own x Te F more' m :=
  ⟨{ h.mid with more := fun w hw ↦ h.mid.more w (hs w hw) }, h.terms, h.lanes⟩

theorem Built.add (h : Built' σ' own x Te F more m) {o v : Nat} (hw : OfrWord m0 o v m) : Built' σ' own x Te F ((o, v) :: more) m :=
  ⟨{ h.mid with more := fun w hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hw) (h.mid.more w) }, h.terms, h.lanes⟩

theorem Built.word (h : Built' σ' own x Te F more m) {o v : Nat} (hm : (o, v) ∈ more) : OfrWord m0 o v m := h.mid.more (o, v) hm

theorem Built.late (h : Built' σ' own x Te F more m) {o v : Nat} (hm : (o, v) ∈ openLate a) : OfrWord m0 o v m := h.mid.words (o, v) hm

/-- The blocks of the terms and of the lanes' factors are held, and are none of `x`. -/
theorem Built.held (h : Built' σ' own x Te F more m) {b : BitVec 64 × Nat} (hb : b ∈ builtBlocks m0 m Te.patterns.length Te.rings.length) : b ∈ own ∧ b ∉ x := by
  refine ⟨h.mid.held b (List.mem_append_right _ hb), fun hx ↦ ?_⟩
  obtain ⟨_, _, -, -, -, hn⟩ := h.mid.transcript
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.1).2.2 b hx b hb rfl

theorem Built.busy_nodup (h : Built' σ' own x Te F more m) : (x ++ builtBlocks m0 m Te.patterns.length Te.rings.length).Nodup := by
  obtain ⟨_, _, -, -, -, hn⟩ := h.mid.transcript
  exact (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.1

/-- **The terms and the factors stay** where a piece of the code leaves their header and their blocks. -/
theorem Built.parts (h : Built' σ' own x Te F more m) (hs : Same m0 a.ps L (own.filter (· ∉ x)) m.dmem m'.dmem) (hL : keepsAll L = true) :
    TermsAt m'.dmem (ofr m0 5248) Te ∧ VecEOf m'.dmem (ofr m0 11864) F ∧ builtBlocks m0 m' Te.patterns.length Te.rings.length = builtBlocks m0 m Te.patterns.length Te.rings.length := by
  simp only [keepsAll, Bool.and_eq_true] at hL
  have ho : ∀ b ∈ builtBlocks m0 m Te.patterns.length Te.rings.length, b ∈ own.filter (· ∉ x) := fun b hb ↦ List.mem_filter.mpr ⟨(h.held hb).1, decide_eq_true (h.held hb).2⟩
  have e1 : Eqs m.dmem m'.dmem (ofr m0 5248) 136 := Eqs.ofFrame hs.frame hL.1.2 (by decide)
  have e2 : Eqs m.dmem m'.dmem (ofr m0 11864) 24 := Eqs.ofFrame hs.frame hL.2 (by decide)
  obtain ⟨t1, t2⟩ := h.terms.keep e1 (hs.held.sub fun b hb ↦ ho b (List.mem_append_left _ hb))
  refine ⟨t1, h.lanes.keep e2 (hs.held.sub fun b hb ↦ ho b (List.mem_append_right _ hb)), ?_⟩
  unfold builtBlocks
  rw [t2, vecBlock_same e2]

/-- **After a quiet piece**: the body's other blocks may be others. -/
theorem Built.quiet (h : Built' σ' own x Te F more m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' m') (hs : Same m0 a.ps L (own.filter (· ∉ x)) m.dmem m'.dmem)
    (hL : keepsAll L = true) (ho : ∀ b ∈ own, b ∉ x → b ∈ own') (hx : ∀ b ∈ x', b ∈ own') (hn : x'.Nodup) (hf : ∀ b ∈ x', b ∈ x ∨ b ∉ own) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built' σ'' own' x' Te F more' m' := by
  obtain ⟨t1, t2, t3⟩ := h.parts hs hL
  refine ⟨?_, t1, t2⟩
  rw [t3]
  have hnd := h.busy_nodup
  refine h.mid.step hk (hs.weaken (L' := L) (fun b hb ↦ ?_) (List.all_eq_true.mpr fun r hr ↦ ?_)) (by simp only [keepsAll, Bool.and_eq_true] at hL; exact hL.1.1) (fun b hb hx ↦ ho b hb fun h ↦ hx (List.mem_append_left _ h))
    (fun b hb ↦ (List.mem_append.mp hb).elim (hx b) fun hb ↦ ho b (h.held hb).1 (h.held hb).2) ?_ (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ (hf b hb).imp_left (List.mem_append_left _))
      fun hb ↦ .inl (List.mem_append_right _ hb)) hm
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨h1, decide_eq_true fun hx ↦ of_decide_eq_true h2 (List.mem_append_left _ hx)⟩
  · rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩)
  · refine List.nodup_append.mpr ⟨hn, (List.nodup_append.mp hnd).2.1, fun b hb b' hb' he ↦ ?_⟩
    subst he
    exact (hf b hb).elim (h.held hb').2 fun hx ↦ hx (h.held hb').1

/-- `IN_TASK` is clear. -/
theorem Built.task (h : Built' σ' own x Te F more m) : m.dmem.get? (itAt tb) = some 0 := task_zero h.mid.kept.inTask

theorem frame_writes {A : Cut2} {g : Nat → BitVec 64} {wr : List (BitVec 64 × Nat)} {lim : List (Nat × Nat × Nat)} (h : frameOnly lim = true) : WritesIn A g wr lim := fun p hp ↦ by
  have := List.all_eq_true.mp h p hp
  rw [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
  exact .inl this

/-- **The state at a leaf** that writes the frame and blocks of `x` only. -/
theorem Built.leaf (h : Built' σ' own x Te F more m) {A : Cut2} {g : Nat → BitVec 64} {wr : List (BitVec 64 × Nat)} {lf : Leaf} (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own wr A g lf m m')
    (hx : ∀ b ∈ wr, b ∈ x) (lim : List (Nat × Nat × Nat)) (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) (hw : writesWithin lf.S lim = true) (hl : WritesIn A g wr lim) (hL : keepsAll (frOf lim) = true)
    (hm : keepsWords (frOf lim) more' = true) (hs : ∀ w ∈ more', w ∈ more) : Built' σ' own x Te F more' m' := by
  obtain ⟨k1, k2, -⟩ := hK (o := 8) (f' := openFrame) lim hsp (Nat.add_comm _ _) hw hl
  refine h.quiet k1 ⟨k2.frame, k2.held.sub fun b hb ↦ ?_, k2.state⟩ hL (fun _ hb _ ↦ hb) (fun b hb ↦ h.mid.held b (List.mem_append_left _ hb))
    (List.nodup_append.mp h.busy_nodup).1 (fun _ hb ↦ .inl hb) (k2.words hm fun w hw ↦ h.mid.more w (hs w hw))
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
  exact List.mem_filter.mpr ⟨h1, decide_eq_true fun hx' ↦ of_decide_eq_true h2 (hx b hx')⟩

/-- **The state at a leaf that calls**, the walk a reading one. -/
theorem leaf_call {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] A g lf m m') (lim : List (Nat × Nat × Nat))
    (hsp : lf.S.reg .rsp = some (.ptr 0 ((0 : Nat) : Int))) (hw : writesWithin lf.S lim = true) (hl : frameOnly lim = true) :
    CallKept rt S σ T pool wp tb cell sc (openFrame + 8) taken a.ps m0 σ' lines own m' ∧ Same m0 a.ps (frOf lim) own m.dmem m'.dmem := by
  obtain ⟨k1, k2, -⟩ := hK (o := 0) (f' := openFrame + 8) lim hsp (Nat.zero_add _) hw (frame_writes hl)
  exact ⟨k1, k2.frame, k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, rfl⟩, k2.state⟩

/-- **A walk** from such a state, that writes the frame and the held blocks `wr`. -/
theorem built_walk (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Built' σ' own x Te F more st.data) (wr : List (BitVec 64 × Nat)) (hwr : ∀ b ∈ wr, b ∈ own) {A : Cut2} {g : Nat → BitVec 64}
    {rs : List (BitVec 64 × Nat)}
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hv : A.vregs = []) (hbd : A.bounds = []) (hrs : A.regions g = frameReg m0 openFrame 16 :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 16 st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own wr A g lf st.data st'.data →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  have hb := kept_clr E.home (by omega) h.mid.kept
  refine open_walk E hb wr hwr hw hv hbd hrs hr hp hpc hregs hwords hlab hal hret hs (allOf_of_forall fun lf hlf st' hl hr' hK ↦ mem_of_allOf cont hlf st' hl hr' fun {o f'} lim hsp ho hwn hlim ↦ ?_)
  obtain ⟨k1, k2, k3⟩ := hK (o := o) (f' := f') lim hsp ho hwn fun p hp ↦ (hlim p hp).imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, fun b n hb ↦ ⟨(h2 b n hb).1, .inr (h2 b n hb).2⟩⟩
  refine ⟨kept_of_clr E.home (by omega) k1 ((k3 _ E.home.taskOff.1 fun p hp h0 b n hbn hq ↦ ?_).trans h.task), k2, k3⟩
  rcases hlim p hp with h1 | ⟨-, h2⟩
  · exact h0 h1.1
  · obtain ⟨-, b', hb', h3⟩ := h2 b n hbn
    exact own_task E hb (hwr b' hb') (h3 _ hq) rfl

/-- **A walk** from such a state, with the facts of its template one after the other; the first register of the template is RSP. The frame is there with `N` bytes of stack arguments. -/
theorem built_go {N : Nat} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Built' σ' own x Te F more st.data) (wr : List (BitVec 64 × Nat)) (hwr : ∀ b ∈ wr, b ∈ own) {A : Cut2} {g : Nat → BitVec 64}
    {rs : List (BitVec 64 × Nat)}
    {regs : List (Reg64 × Sym)} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 openFrame N :: rs)
    (hr : AllOf (Seen S m0 N st.data.dmem) rs) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (he : A.regs = (.rsp, .ptr 0 8) :: regs) (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (A.envAt k g st.data)) regs)
    (hwords : AllOf (fun w ↦ WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat) A.words)
    (hlab : AllOf (fun p ↦ (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p ↦ p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : AllOf (fun p ↦ VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs) (hbd : AllOf (fun p ↦ (p.1.eval (A.envAt k g st.data)).toNat < p.2) A.bounds)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own wr A g lf st.data st'.data →
      Eventually (step1 Host.exe) R st') lv) (hN : N ≤ 16 := by decide) : Eventually (step1 Host.exe) R st := by
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  have hb := kept_clr E.home (by omega) h.mid.kept
  refine open_walk_all E hb wr hwr hw (fun p hp ↦ mem_of_allOf hv hp) (fun p hp ↦ mem_of_allOf hbd hp) hrs (fun r hx ↦ mem_of_allOf hr hx) hp hpc (fun p hp ↦ ?_) (fun w hx ↦ mem_of_allOf hwords hx) (fun p hp ↦ mem_of_allOf hlab hp)
    (fun p hp ↦ mem_of_allOf hal hp) hret hs (allOf_of_forall fun lf hlf st' hl hr' hK ↦ mem_of_allOf cont hlf st' hl hr' fun {o f'} lim hsp ho hwn hlim ↦ ?_) hN
  · rw [he] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [show (Sym.ptr 0 8).eval (A.envAt k g st.data) = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 from rfl, show (A.envAt k g st.data).base 0 = (((A.regions g)[0]?).map (·.1)).getD 0 from rfl, hrs]
      exact h.mid.kept.rsp.trans (body_rsp openFrame)
    · exact mem_of_allOf hregs hp
  obtain ⟨k1, k2, k3⟩ := hK (o := o) (f' := f') lim hsp ho hwn fun p hp ↦ (hlim p hp).imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, fun b n hb ↦ ⟨(h2 b n hb).1, .inr (h2 b n hb).2⟩⟩
  refine ⟨kept_of_clr E.home (by omega) k1 ((k3 _ E.home.taskOff.1 fun p hp h0 b n hbn hq ↦ ?_).trans h.task), k2, k3⟩
  rcases hlim p hp with h1 | ⟨-, h2⟩
  · exact h0 h1.1
  · obtain ⟨-, b', hb', h3⟩ := h2 b n hbn
    exact own_task E hb (hwr b' hb') (h3 _ hq) rfl

/-- **An element of a `Vec`** whose block is held, as a region. -/
theorem elem_seen {α : Type} {v p : BitVec 64} {size align : Nat} {elem : BitVec 64 → α → Prop} {xs : List α} {d : DataMem} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k)
    (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' lines own m) (hv : VecOfAt d v p size align elem xs) (ho : ∀ b ∈ vecBlock d v size, b ∈ own) {i : Nat} (hi : i < xs.length) (h0 : 0 < size) :
    ∃ b ∈ vecBlock d v size, b.1 = p ∧ size * i + size ≤ b.2 ∧ Seen S m0 16 m.dmem (off p (size * i), size) := by
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  have hle : size * i + size ≤ size * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  rcases hv.held with h | ⟨b, hb, rfl, hn⟩
  · omega
  · exact ⟨b, hb, rfl, by omega, clr_own E (kept_clr E.home (by omega) hk) (ho b hb) (by omega) h0⟩

/-- **Element `i` of `gamma`**, which is at `gp`. -/
theorem Built.gamma (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Built' σ' own x Te F more m) {gp : BitVec 64} (hw : OfrWord m0 5256 gp.toNat m) {i : Nat} (hi : i < Te.gamma.size) :
    Seen S m0 16 m.dmem (off gp (24 * i), 24) ∧ EsAt m.dmem (off gp (24 * i)) [Te.gamma.getD i 0] := by
  obtain ⟨p, hp⟩ := h.terms.1
  have h1 := hp.words.1
  rw [ofr_off] at h1
  have e : p = gp := BitVec.eq_of_toNat_eq (h1.symm.trans hw.2)
  subst e
  have hi' : i < Te.gamma.toList.length := by rw [Array.length_toList]; exact hi
  obtain ⟨b, hb, -, -, hs⟩ := elem_seen E h.mid.kept hp (fun b hb ↦ (h.held (List.mem_append_left _ (mem_termsBlocks.mpr (.inl hb)))).1) hi' (by decide)
  refine ⟨hs, ?_⟩
  have := hp.2.2.2.2.2.2 i hi'
  rw [show Te.gamma.getD i 0 = Te.gamma.toList[i] by simp [Array.getD_eq_getD_getElem?, hi]]
  refine ⟨hs.noWrap, ?_⟩
  rw [show [Te.gamma.toList[i]].flatMap LeanVM.Parameters.E.toBytes = (Te.gamma.toList[i]).toBytes by simp]
  exact this

end

#guard_axioms built_walk
#guard_axioms built_go
#guard_axioms Built.gamma

end

end ProverAsm.Whir.Open
