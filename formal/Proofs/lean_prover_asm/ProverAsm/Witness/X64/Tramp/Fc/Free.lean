module

public import ProverAsm.Witness.X64.Tramp.Fc.RoundEnd
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: a task's frees, its end and the return

- `free_step`: a cut whose walk calls `free` of the trampoline's newest block (`c27`: `u`, `c35`:
  the state, `c37`: the inputs), and the cut after it in every state that the call's return allows, the block given back;
- `c27_step`, `c35_step`, `c37_step`: the three frees, the task's slot done (`ExtDone` up to it);
- `c39_step`: a task's end, on to the head at the next task or to the epilogue (`c880`);
- `c880_exit`: the epilogue returns (`FcPost`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A task's facts once its slot is done, the claim holding the blocks `bs g`. -/
def PF [Kraken.Labels] (x : Ctx) (bs : (Nat → BitVec 64) → List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start ((g 25).toNat + 1) d.dmem ∧ d.df = false ∧ x.Held (bs g)

/-- After `u`'s `free`: the state and the inputs. -/
def bs35 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g 33, 102400), (g 32, 102400)]

/-- After the state's `free`: the inputs. -/
def bs37 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g 32, 102400)]

/-- At the epilogue (`c880`): the claim's tasks done. -/
def P880 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ ExtDone x x.start x.stop d.dmem ∧ d.df = false

/-- The heap part at the epilogue: the extent's blocks of the claim's tasks. -/
def H880 (x : Ctx) (_ : Nat → BitVec 64) : BitVec 64 → Prop := x.Exts x.start x.stop

/-- **What the return leaves**: the callee-saved registers, the direction flag clear and the extent's blocks of the claim's tasks the
model's. -/
def FcPost (x : Ctx) (m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → m'.regs.get64 r = x.m0.regs.get64 r) ∧ m'.df = false ∧ ExtDone x x.start x.stop m'.dmem

/-- The slot `t`'s `25` rounds done finish task `t`. -/
theorem ExtDone.succ {x : Ctx} {a t : Nat} {d : DataMem} (h : ExtDone x a t d)
    (hs : SlotDone x t 25 d) : ExtDone x a (t + 1) d := fun t' h1 h2 r hr k hk ↦ by
  by_cases ht : t' < t
  · exact h t' h1 ht r hr k hk
  · obtain rfl : t' = t := by omega
    exact hs r hr k hk

section
variable [Host] {k : Nat} {x : Ctx} {tb : BitVec 64}

/-- **A free step**: from a cut `A` whose walk calls `free` of the trampoline's newest block (the
ghost `j`), the cut `B` after the call, the block given back. -/
theorem free_step (hp : Placed code k) (hx : Ok x) {A B : Cut2}
    (hArs : A.rs = rs9) (hAl : A.labels = labs) (hAro : A.ro = [1, 2, 3, 5, 6, 7, 8]) (hBrs : B.rs = rs9)
    (hBal : B.aliases = baseAliases ++ []) (hBbd : B.bounds = [frameAlign])
    {S : SState} (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], S, .call "free" B.i⟩])
    (hret : ∀ g d, (A.envAt k g d).ret = (Host.addrOf (k + B.i)).toBitVec)
    (hwi : writesWithin S [(4, 0, 8)] = true) (hrspS : S.reg .rsp = some (.ptr 4 0)) {j : Nat}
    (hrdiS : S.reg .rdi = some (.var j))
    (hok : callOk2 [] [] [] A B 9 S [(4, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) A B) = true)
    {bs : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) A P g st (rtRel x.Oth))
    (hPF : PF x (fun g ↦ (g j, 102400) :: bs g) g st.data) :
    Eventually (x.tr ((g j, 102400) :: bs g)) (fun st' ↦
      AllocCall x.rt x.S tb x.R x.W x.m0 ((g j, 102400) :: bs g) st' fun bs' st2 ↦
        ∃ g', At2 k x.m0 48 x.Out (Hb x) B (PF x bs) g' st2 (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs' = bs g') st := by
  obtain ⟨hb, ht, hext, hdf, hheld⟩ := hPF
  have f20 := hb.1.1
  refine At2.walkR allocRun hp hA (cut_in hx hA hArs hAl hAro hb _) (cuts := cuts) (jt := jumpTable code) hw ⟨hret g st.data, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := A.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8)]) hwi
  have hWs : ∀ a, InLim env [(4, 0, 8)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := A) (by rw [hArs]; rfl) f20 (by decide) h
  have hk1 := hm.kept_ro hA.wf
  have hext1 := hext.frame hx ht.2.1 hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h)
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspS]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (region4At (c := A) (by rw [hArs]; rfl)), f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = g j := hm.regs .rdi (.var j) hrdiS
  have he : List.erase ((g j, 102400) :: bs g) (g j, 102400) = bs g := List.erase_cons_head ..
  refine .done _ (.free (hx.heapCall hrsp (hA.kept.trans hk1).off (hm.df.trans hdf)) hpc.1 (b := (g j, 102400)) List.mem_cons_self hrdi
    fun st2 hq ↦ ⟨gC [] [] [] env st2.data, ?_, rfl, he⟩)
  rw [he] at hq
  refine back_ret (σc := []) (res := []) (lim := [(4, 0, 8)]) hx hA (fun r b n hr i hi ↦ regions_fixed hx hA hArs hAl hb hr hi) hb hm hpc
    hrsp hq hok hBrs hBal hBbd (fun _ _ ↦ rfl) (fun a h ↦ ?_)
    ⟨hb, ht, hx.extBack ht.2.1 hrsp hext1 hq, hq.df, ⟨fun b hb ↦ hheld.1 b (List.mem_cons_of_mem _ hb), hheld.2.of_cons⟩⟩
  rcases h with h | h
  · exact .inl (covered_all (gC_gok _ _ _ _ _) hcov h)
  · exact .inr (.inl h)

/-- **`u`'s free** (`c27`), the task's slot done. -/
theorem c27_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c27 (P27 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g)) (fun st' ↦ AllocCall x.rt x.S tb x.R x.W x.m0 (blks g) st' fun bs' st2 ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) c35 (PF x bs35) g' st2 (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs' = bs35 g') st := by
  obtain ⟨⟨⟨hb, ht, hext, hdf, -, -, -, -, -⟩, -, -, -, -, -, -, hheld⟩, hsl⟩ := hA.p
  obtain ⟨hwi, hrsp, hrdi, hcov⟩ := w27_chk
  exact free_step (A := c27) (B := c35) (S := w27.S0) hp hx rfl rfl rfl rfl rfl rfl w27
    (fun _ _ ↦ rfl) hwi hrsp hrdi w27_call hcov
    (bs := bs35) hA ⟨hb, ht, hext.succ hsl, hdf, hheld⟩

/-- **The state's free** (`c35`). -/
theorem c35_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c35 (PF x bs35) g st (rtRel x.Oth)) :
    Eventually (x.tr (bs35 g)) (fun st' ↦ AllocCall x.rt x.S tb x.R x.W x.m0 (bs35 g) st' fun bs' st2 ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) c37 (PF x bs37) g' st2 (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs' = bs37 g') st := by
  obtain ⟨hwi, hrsp, hrdi, hcov⟩ := w35_chk
  exact free_step (A := c35) (B := c37) (S := w35.S0) hp hx rfl rfl rfl rfl rfl rfl w35
    (fun _ _ ↦ rfl) hwi hrsp hrdi w35_call hcov
    (bs := bs37) hA hA.p

/-- **The inputs' free** (`c37`). -/
theorem c37_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c37 (PF x bs37) g st (rtRel x.Oth)) :
    Eventually (x.tr (bs37 g)) (fun st' ↦ AllocCall x.rt x.S tb x.R x.W x.m0 (bs37 g) st' fun bs' st2 ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) c39 (PF x fun _ ↦ []) g' st2 (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs' = []) st := by
  obtain ⟨hwi, hrsp, hrdi, hcov⟩ := w37_chk
  exact free_step (A := c37) (B := c39) (S := w37.S0) hp hx rfl rfl rfl rfl rfl rfl w37
    (fun _ _ ↦ rfl) hwi hrsp hrdi w37_call hcov
    (bs := fun _ ↦ []) hA hA.p

/-- **A task's end** (`c39`): the head at the next task, or the epilogue after the claim's last
one. -/
theorem c39_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c39 (PF x fun _ ↦ []) g st (rtRel x.Oth)) :
    Eventually (x.tr []) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) head (Ph x) g' st' (rtRel x.Oth) ∧ (g' 25).toNat = (g 25).toNat + 1) ∨
        ∃ g', At2 k x.m0 48 x.Out (H880 x) c880 (P880 x) g' st' (rtRel x.Oth) ∧ (g 25).toNat + 1 = x.stop) st := by
  obtain ⟨hb, ht, hext, hdf, -⟩ := hA.p
  have f20 := hb.1.1
  have f28 := hb.2.2.2.2.2
  have hstop : x.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hb []) (cuts := cuts) (jt := jumpTable code) w39 ⟨trivial, trivial, trivial⟩ ?_
  let env := c39.envAt k g st.data
  have e1 : g 25 + 1#64 = BitVec.ofNat 64 ((g 25).toNat + 1) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e25 : gOf σ39 env 25 = BitVec.ofNat 64 ((g 25).toNat + 1) := e1
  have t1 : (gOf σ39 env 25).toNat = (g 25).toNat + 1 := by
    have := ht.2.1
    rw [e25, BitVec.toNat_ofNat]; omega
  have hcond : ∀ b, CondsOk env
      [(SBool.cmp .eq .W64 (.bin .add .W64 (.var 25) (.lit 1)) (.var 28), b)] →
      (b = true ↔ (g 25).toNat + 1 = x.stop) := by
    intro b hc
    have h : (g 25 + 1#64 == g 28) = b := hc.1
    rw [f28, e1] at h
    have := ht.2.1
    constructor
    · intro hb'
      subst hb'
      have := congrArg BitVec.toNat (beq_iff_eq.mp h)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hstop] at this
      exact this
    · intro he
      rw [he] at h
      cases b
      · simp at h
      · rfl
  have hWs : ∀ q, InLim env [(4, 72, 80)] q → scratchRet x.m0 x.S q :=
    fun q h ↦ hx.limIn (c := c39) (by rfl) f20 (by decide) h
  have common : ∀ (st' : MachineState) (S : SState), Match env S st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim env [(4, 72, 80)]) →
      ExtDone x x.start ((g 25).toNat + 1) st'.data.dmem ∧
        st'.data.df = false := fun st' S hm hW ↦
    ⟨hext.frame hx ht.2.1 hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h), hm.df.trans hdf⟩
  have hb' : BaseG x (gOf σ39 env) := hb
  have hab := fun (B : Cut2) (d : MachineData) (hrs : B.rs.take 9 = rs9)
      (hal : B.aliases = baseAliases ++ []) (hbd : B.bounds = [frameAlign]) ↦
    base_aliases_bounds (k := k) (d := d) (B := B) hx hrs hal hbd hb' fun q hq ↦ by cases hq
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the claim's last task: the epilogue
    have hlast := (hcond true hc).mp rfl
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 72, 80)]) w39_within
    obtain ⟨h2, h3⟩ := common st' _ hm hW
    refine .done _ (.inr ⟨_, hA.nextF hm hpc (B := c880) (σ := σ39) (p := 9)
      (lim := [(4, 72, 80)]) w39_edge880 (fresh2_none (by decide)) (hab c880 st'.data rfl rfl rfl).1
      (hab c880 st'.data rfl rfl rfl).2
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w39_cov880 (H' := H880 x (gOf σ39 env))
        fun a h ↦ by
          obtain ⟨t, a1, a2, a3⟩ := h; exact ⟨t, a1, by omega, a3⟩)
      ⟨hb', by rw [← hlast]; exact h2, h3⟩, hlast⟩)
  · -- the next task: the head
    have hnext : (g 25).toNat + 1 < x.stop := by
      have h := hcond false hc
      have := ht.2.1
      refine Classical.byContradiction fun hc' ↦ ?_
      exact absurd (h.mpr (by omega)) (by decide)
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 72, 80)]) w39_within
    obtain ⟨h2, h3⟩ := common st' _ hm hW
    refine .done _ (.inl ⟨_, hA.nextF hm hpc (B := head) (σ := σ39) (p := 9)
      (lim := [(4, 72, 80)]) w39_edge44 (fresh2_none (by decide)) (hab head st'.data rfl rfl rfl).1
      (hab head st'.data rfl rfl rfl).2
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w39_cov44 (H' := Hh x (gOf σ39 env))
        fun a h ↦ by
          show x.Exts x.start (gOf σ39 env 25).toNat a
          rw [t1]; exact h)
      ⟨hb', ⟨by rw [t1]; have := ht.1; omega, by rw [t1]; exact hnext, ?_⟩,
        by rw [t1]; exact h2, h3⟩, t1⟩)
    rw [t1]
    show 4096#64 + g 29 = _
    rw [ht.2.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **The return**: from the epilogue, the trampoline returns with `FcPost`. -/
theorem c880_exit (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (H880 x) c880 (P880 x) g st (rtRel x.Oth)) :
    Eventually (x.tr []) (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ FcPost x st'.data) st := by
  obtain ⟨hb, hext, hdf⟩ := hA.p
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hb []) (cuts := cuts) (jt := jumpTable code) w880 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc (lim := []) w880_exit.1
  have hso := hm.sameOutside_within hA.wf (lim := []) w880_exit.2
  exact .done _ ⟨h1, h2, (saved_rt _ h3 fun _ h ↦ h).1, hm.df.trans hdf,
    hext.frame hx (Nat.le_refl _) hso fun a ⟨q, hq, _⟩ ↦ by cases hq⟩

end

end

end ProverAsm.Witness.X64.Tramp.Fc
