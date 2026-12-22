module

public import ProverAsm.Witness.X64.Tramp.Fc.RoundEnd
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: a task's frees, its end and the return

- `free_step`: a cut whose walk calls `free` of the trampoline's newest block (`c27`: `u`, `c35`:
  the state, `c37`: the inputs) reaches the cut after the call, the block given back;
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

/-- A task's facts once its slot is done, with the trampoline's live blocks `bs g`. -/
def PF [Kraken.Labels] (x : Ctx) (bs : (Nat → BitVec 64) → List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start ((g 25).toNat + 1) d.dmem ∧ d.df = false ∧
    (∀ b ∈ bs g, b.1 ≠ 0) ∧ x.RtNow (bs g) d.dmem

/-- The live blocks at the frees: `u`, the state, the inputs. -/
def bs27 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  [(g 34, 102400), (g 33, 102400), (g 32, 102400)]

/-- After `u`'s `free`: the state and the inputs. -/
def bs35 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g 33, 102400), (g 32, 102400)]

/-- After the state's `free`: the inputs. -/
def bs37 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g 32, 102400)]

/-- At the epilogue (`c880`): the claim's tasks done, the runtime as at the entry. -/
def P880 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ x.RtNow [] d.dmem ∧ ExtDone x x.start x.stop d.dmem ∧ d.df = false

/-- The heap part at the epilogue: the extent's blocks of the claim's tasks. -/
def H880 (x : Ctx) (_ : Nat → BitVec 64) : BitVec 64 → Prop := x.Exts x.start x.stop

/-- **What the return leaves**: the callee-saved registers, the direction flag clear, the runtime
as at the entry, the extent's blocks of the claim's tasks the model's, and memory changed only on
the scratch stack, in those blocks, the runtime's memory at the entry and where there was no data
memory. -/
def FcPost [Kraken.Labels] (x : Ctx) (m' : MachineData) : Prop :=
  Saved x.m0 m' ∧ m'.df = false ∧ x.RtNow [] m'.dmem ∧ ExtDone x x.start x.stop m'.dmem ∧
    SameOutside x.m0.dmem m'.dmem
      (fun q ↦ scratch x.m0 x.S q ∨ x.Exts x.start x.stop q ∨ x.σ0.own q ∨ Unm x.m0 q)

/-- The slot `t`'s `25` rounds done finish task `t`. -/
theorem ExtDone.succ {x : Ctx} {a t : Nat} {d : DataMem} (h : ExtDone x a t d)
    (hs : SlotDone x t 25 d) : ExtDone x a (t + 1) d := fun t' h1 h2 r hr k hk ↦ by
  by_cases ht : t' < t
  · exact h t' h1 ht r hr k hk
  · obtain rfl : t' = t := by omega
    exact hs r hr k hk

section
variable [Host] {k : Nat} {x : Ctx}

/-- The finished blocks survive a call that writes the runtime's memory, the unmapped, the callee's
stack and a block of the trampoline's. -/
theorem Ok.extCall (hx : Ok x) {t : Nat} (ht : t ≤ x.written) {m1 m2 : MachineData}
    (hrsp : rspOf m1 = x.fr - 8#64) (h : ExtDone x x.start t m1.dmem) {p : BitVec 64}
    (hp : ∀ a, InRange p 102400 a → x.σ0.own a ∨ Unm x.m0 a)
    (hs : SameOutside m1.dmem m2.dmem
      (fun a ↦ x.σ0.own a ∨ Unm x.m0 a ∨ scratch m1 x.S' a ∨ InRange p 102400 a)) :
    ExtDone x x.start t m2.dmem :=
  h.frame ht hs fun a h hin ↦ by
    have ho := hx.extOff a hin
    rcases h with h | h | h | h
    · exact ho.2.1 h
    · exact (hx.blockOff (.inr h)).2.2.1 hin
    · exact ho.1 (hx.callee_out hrsp h).1
    · exact (hx.blockOff (hp a h)).2.2.1 hin

/-- **`free` of the trampoline's newest block**, at the call leaf of a walk from `A` to `B`: the
runtime without the block, the finished blocks kept. -/
theorem free_call (hx : Ok x) (hfs : FreeSpec x.rt x.S') {A B : Cut2}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 48 x.Out H A P g st)
    (hArs : A.rs = rs9) (hAl : A.labels = labs) (hb : BaseG x g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hrsp : rspOf st1.data = x.fr - 8#64) {p : BitVec 64} (hrdi : reg st1.data .rdi = p)
    (hp0 : p ≠ 0) {bs : List (BitVec 64 × Nat)} (hrt : x.RtNow ((p, 102400) :: bs) st1.data.dmem)
    (hdf : st1.data.df = false) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 9 S lim [] [] = true) (hBrs : B.rs = rs9)
    (hBal : B.aliases = baseAliases ++ []) (hBbd : B.bounds = [frameAlign])
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ H g a →
      InLim (B.envAt k (gC [] [] [] (A.envAt k g st.data) d) d) B.dirty a ∨
        H' (gC [] [] [] (A.envAt k g st.data) d) a ∨ x.Out a ∨ Unm x.m0 a)
    (hP : ∀ st2 : MachineState, x.RtNow bs st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a ↦ x.σ0.own a ∨ Unm x.m0 a ∨ scratch st1.data x.S' a ∨ InRange p 102400 a) →
      Kept st1.data.dmem st2.data.dmem → st2.data.df = false →
      P' (gC [] [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k x.m0 48 x.Out H' B P' (gC [] [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn⟩ := hrt
  have hk0 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hcell : ∀ i < x.T, ∀ q, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes q →
      ¬ scratch st1.data x.S' q := fun i hi q hq hs ↦
    (hx.offStack q (hx.callee_out hrsp hs).1).2.2 i hi (.inl hq)
  have hmem : (p, 102400) ∈ σ.live := by rw [hlive]; simp
  obtain ⟨hM, hNW, -⟩ := hrtσ.2.1.2.2 _ hmem
  have hG : ∀ a, InRange p 102400 a → x.σ0.own a ∨ Unm x.m0 a := fun a h ↦ by
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
    exact hborn _ List.mem_cons_self j hj
  have fixA : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        FixedByte x (b + BitVec.ofNat 64 i) := fun r b n hr i hi ↦
    regions_fixed hx hA hArs hAl hb hr hi
  refine At2.call hA hm hpc (σ := []) (hfs σ 102400)
    ⟨⟨hx.rtPre hrsp hk0 hrtσ hown, .inr ⟨by rw [hrdi]; exact hmem, by rw [hrdi]; exact hM,
      by rw [hrdi]; exact hNW⟩⟩, hdf⟩ rfl (res := []) (resM := []) (p := 9) (lim := lim)
    (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ InRange p 102400 a ∨
      (st1.data.dmem.get? a).isNone) hok fun st2 ⟨hq, hdf2⟩ ↦ ?_
  obtain ⟨σ', hpost, hres⟩ := RtNow.free hx.tls htls hlive hown hborn hk0 hcell hrdi hp0 hq
  have hce := CallEff.of_rtpost (E := A.envAt k g st.data) (Out := x.Out) (B := B)
    (g' := gC [] [] [] (A.envAt k g st.data) st2.data) (p := 9) (clim := [])
    hpost hk0 (fun a h ↦ (hown a h).imp_left .inr) (fun a h ↦ .inl (.inl (hx.callee_out hrsp h).2))
    (fun a h ↦ (hG a h).imp_left .inr)
    (fun r b n hr i hi ↦ hk0 _ (hx.fixed_off (fixA r b n hr i hi)).2.2.2)
    (fun r b n hr i hi h ↦ by
      have hf := fixA r b n hr i hi
      rcases h with h | h | h
      · rcases hown _ h with h' | h'
        · exact (hx.fixed_off hf).1 h'
        · exact (hx.fixed_off hf).2.1 h'
      · exact hx.fixed_callee hf hrsp h
      · rcases hG _ h with h' | h'
        · exact (hx.fixed_off hf).1 h'
        · exact (hx.fixed_off hf).2.1 h')
  have hb' : BaseG x (gC [] [] [] (A.envAt k g st.data) st2.data) := hb
  have hab := base_aliases_bounds (k := k) (d := st2.data) hx (by rw [hBrs]; rfl) hBal hBbd hb'
    (fun q hq ↦ by cases hq)
  refine ⟨hce, (fun c hc ↦ absurd hc List.not_mem_nil), fresh2_none (by rw [hBrs]; decide),
    hab.1, hab.2, hcov st2.data, hP st2 hres (hpost.2.2.2.1.mono fun a h ↦ ?_) hpost.1.2 hdf2⟩
  rcases h with h | h | h | h
  · exact (hown a h).elim .inl fun h ↦ .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · refine .inr (.inl ?_)
    unfold Unm
    cases h0 : x.m0.dmem.get? a
    · rfl
    · have := hk0 a (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- **A free step**: from a cut `A` whose walk calls `free` of the trampoline's newest block (the
ghost `j`), the cut `B` after the call, the block given back. -/
theorem free_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S') {A B : Cut2}
    (hArs : A.rs = rs9) (hAl : A.labels = labs) (hBrs : B.rs = rs9) (hBal : B.aliases = baseAliases ++ []) (hBbd : B.bounds = [frameAlign])
    {S : SState} (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], S, .call "free" B.i⟩])
    (hret : ∀ g d, (A.envAt k g d).ret = (Host.addrOf (k + B.i)).toBitVec)
    (hwi : writesWithin S [(4, 0, 8)] = true) (hrspS : S.reg .rsp = some (.ptr 4 0)) {j : Nat}
    (hrdiS : S.reg .rdi = some (.var j))
    (hok : callOk2 [] [] [] A B 9 S [(4, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) A B) = true)
    {bs : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) A P g st)
    (hPF : PF x (fun g ↦ (g j, 102400) :: bs g) g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) B (PF x bs) g' st' ∧ g' 25 = g 25) st := by
  obtain ⟨hb, ht, hext, hdf, hnz, hrt⟩ := hPF
  have hj0 : g j ≠ 0 := hnz _ List.mem_cons_self
  have f20 := hb.1.1
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨hret g st.data, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := A.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8)]) hwi
  have hWs : ∀ a, InLim env [(4, 0, 8)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := A) (by rw [hArs]; rfl) f20 (by decide) h
  have hk1 := hm.kept_ro hA.wf
  have hrt1 := Ctx.RtNow.frame hrt hk1 hW fun a h ↦ hx.stackOff (hWs a h)
  have hext1 := hext.frame (by omega) hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h)
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspS]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (region4At (c := A) (by rw [hArs]; rfl)), f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = g j := hm.regs .rdi (.var j) hrdiS
  refine (free_call hx hfs hA hArs hAl hb hm hpc hrsp hrdi hj0 hrt1 (hm.df.trans hdf) hok hBrs
    hBal hBbd (fun d a h ↦ ?_) fun st2 hrt2 hs2 _ hdf2 ↦ ?_).mono fun st2 h ↦ ⟨_, h, rfl⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcov h)
    · exact .inr (.inl h)
  · have hblk : ∀ a, InRange (g j) 102400 a → x.σ0.own a ∨ Unm x.m0 a := fun a h ↦
      rtNow_block hrt1 List.mem_cons_self h
    have e : gC [] [] [] env st2.data = g := funext fun _ ↦ rfl
    rw [e]
    exact ⟨hb, ht, hx.extCall (by omega) hrsp hext1 hblk hs2, hdf2,
      fun b hb ↦ hnz b (List.mem_cons_of_mem _ hb), hrt2⟩

/-- **`u`'s free** (`c27`), the task's slot done. -/
theorem c27_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c27 (P27 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) c35 (PF x bs35) g' st' ∧ g' 25 = g 25) st := by
  obtain ⟨⟨⟨hb, ht, hext, hdf, -, h32, -, -, -⟩, h33, -, -, h34, -, -, hrt⟩, hsl⟩ := hA.p
  obtain ⟨hwi, hrsp, hrdi, hcov⟩ := w27_chk
  exact free_step (A := c27) (B := c35) (S := w27.S0) hp hx hfs rfl rfl rfl rfl rfl w27
    (fun _ _ ↦ rfl) hwi hrsp hrdi w27_call hcov
    (bs := bs35) hA ⟨hb, ht, hext.succ hsl, hdf, fun b hb ↦ by
      simp only [bs35, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption, hrt⟩

/-- **The state's free** (`c35`). -/
theorem c35_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c35 (PF x bs35) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) c37 (PF x bs37) g' st' ∧ g' 25 = g 25) st := by
  obtain ⟨hwi, hrsp, hrdi, hcov⟩ := w35_chk
  exact free_step (A := c35) (B := c37) (S := w35.S0) hp hx hfs rfl rfl rfl rfl rfl w35
    (fun _ _ ↦ rfl) hwi hrsp hrdi w35_call hcov
    (bs := bs37) hA hA.p

/-- **The inputs' free** (`c37`). -/
theorem c37_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c37 (PF x bs37) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) c39 (PF x fun _ ↦ []) g' st' ∧ g' 25 = g 25) st := by
  obtain ⟨hwi, hrsp, hrdi, hcov⟩ := w37_chk
  exact free_step (A := c37) (B := c39) (S := w37.S0) hp hx hfs rfl rfl rfl rfl rfl w37
    (fun _ _ ↦ rfl) hwi hrsp hrdi w37_call hcov
    (bs := fun _ ↦ []) hA hA.p

/-- **A task's end** (`c39`): the head at the next task, or the epilogue after the claim's last
one. -/
theorem c39_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c39 (PF x fun _ ↦ []) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) head (Ph x) g' st' ∧ (g' 25).toNat = (g 25).toNat + 1) ∨
        ∃ g', At2 k x.m0 48 x.Out (H880 x) c880 (P880 x) g' st') st := by
  obtain ⟨hb, ht, hext, hdf, -, hrt⟩ := hA.p
  have f20 := hb.1.1
  have f28 := hb.2.2.2.2.2
  have hstop : x.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w39 ⟨trivial, trivial, trivial⟩ ?_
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
      x.RtNow [] st'.data.dmem ∧ ExtDone x x.start ((g 25).toNat + 1) st'.data.dmem ∧
        st'.data.df = false := fun st' S hm hW ↦
    ⟨Ctx.RtNow.frame hrt (hm.kept_ro hA.wf) hW fun a h ↦ hx.stackOff (hWs a h),
      hext.frame (by omega) hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h), hm.df.trans hdf⟩
  have hb' : BaseG x (gOf σ39 env) := hb
  have hab := fun (B : Cut2) (d : MachineData) (hrs : B.rs.take 9 = rs9)
      (hal : B.aliases = baseAliases ++ []) (hbd : B.bounds = [frameAlign]) ↦
    base_aliases_bounds (k := k) (d := d) (B := B) hx hrs hal hbd hb' fun q hq ↦ by cases hq
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the claim's last task: the epilogue
    have hlast := (hcond true hc).mp rfl
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 72, 80)]) w39_within
    obtain ⟨h1, h2, h3⟩ := common st' _ hm hW
    refine .done _ (.inr ⟨_, hA.nextF hm hpc (B := c880) (σ := σ39) (p := 9)
      (lim := [(4, 72, 80)]) w39_edge880 (fresh2_none (by decide)) (hab c880 st'.data rfl rfl rfl).1
      (hab c880 st'.data rfl rfl rfl).2
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w39_cov880 (H' := H880 x (gOf σ39 env))
        fun a h ↦ by
          obtain ⟨t, a1, a2, a3⟩ := h; exact ⟨t, a1, by omega, a3⟩)
      ⟨hb', h1, by rw [← hlast]; exact h2, h3⟩⟩)
  · -- the next task: the head
    have hnext : (g 25).toNat + 1 < x.stop := by
      have h := hcond false hc
      have := ht.2.1
      refine Classical.byContradiction fun hc' ↦ ?_
      exact absurd (h.mpr (by omega)) (by decide)
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 72, 80)]) w39_within
    obtain ⟨h1, h2, h3⟩ := common st' _ hm hW
    refine .done _ (.inl ⟨_, hA.nextF hm hpc (B := head) (σ := σ39) (p := 9)
      (lim := [(4, 72, 80)]) w39_edge44 (fresh2_none (by decide)) (hab head st'.data rfl rfl rfl).1
      (hab head st'.data rfl rfl rfl).2
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w39_cov44 (H' := Hh x (gOf σ39 env))
        fun a h ↦ by
          show x.Exts x.start (gOf σ39 env 25).toNat a
          rw [t1]; exact h)
      ⟨hb', ⟨by rw [t1]; have := ht.1; omega, by rw [t1]; exact hnext, ?_⟩, h1,
        by rw [t1]; exact h2, h3⟩, t1⟩)
    rw [t1]
    show 4096#64 + g 29 = _
    rw [ht.2.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **A byte from the claim's stack's bottom to the entry's RSP** is on the scratch stack. -/
theorem Ok.scratchOf (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat) : scratch x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  show (a - x.lo).toNat < x.S
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  simp only [Ctx.rsp0] at *
  omega

/-- **The return**: from the epilogue, the trampoline returns with `FcPost`. -/
theorem c880_exit (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (H880 x) c880 (P880 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ FcPost x st'.data) st := by
  obtain ⟨hb, hrt, hext, hdf⟩ := hA.p
  have f20 := hb.1.1
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hS := hx.big
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w880 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) w880_exit.1
  have hso := hm.sameOutside_within hA.wf (lim := []) w880_exit.2
  have hk := hm.kept_ro hA.wf
  have none : ∀ a, InLim (c880.envAt k g st.data) [] a → False := fun a ⟨q, hq, _⟩ ↦ by cases hq
  refine .done _ ⟨h1, h2, h3, hm.df.trans hdf, Ctx.RtNow.frame hrt hk hso fun a h ↦ (none a h).elim,
    hext.frame (by have := hx.inside; omega) hso (fun a h ↦ (none a h).elim), h4.mono ?_⟩
  rintro q (h | h | h | h)
  · rw [List.append_nil] at h
    obtain ⟨⟨r, lo, hi⟩, hq, b, sz, hb', h1, h2⟩ := h
    simp only [c880, base, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [show (c880.envAt k g st.data).regions[0]? = some (g 17, 56) from rfl,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [g17] at h1 h2
      have e : (x.rsp0 - 48#64).toNat = x.rsp0.toNat - 48 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
      rw [e] at h1 h2
      exact .inl (hx.scratchOf (by simp only [Ctx.rsp0] at *; omega) (by simp only at h2; omega))
    · rw [region4At (c := c880) rfl, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [f20] at h1 h2
      have e : (x.fr - 8#64).toNat = x.fr.toNat - 8 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [e] at h1 h2
      exact .inl (hx.scratchOf (by simp only [Ctx.rsp0] at *; omega) (by simp only at h2; omega))
  · exact .inr (.inl h)
  · rcases h with h | h
    · refine .inl (hx.scratchOf ?_ ?_) <;>
      · have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *
            omega), BitVec.toNat_sub, BitVec.toNat_ofNat]
          simp only [Ctx.rsp0] at *; omega
        rw [inRange_iff (by rw [e]; simp only [Ctx.rsp0] at *; omega), e] at h
        simp only [Ctx.rsp0] at *
        omega
    · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end

end

end ProverAsm.Witness.X64.Tramp.Fc
