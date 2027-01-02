module

public import ProverAsm.Bus.X64.LayoutOf.Body.Entry
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `layout_of`'s body: rules for its calls and its blocks

- `AtB.word`, `AtB.reg`, `leafWord`: what a cut or a leaf knows, as facts of the memory;
- `AtB.alloc`: a call of `malloc`; its block is closed, and holds nothing known;
- `AtB.recut`: the same state at another cut of the same directive: blocks opened or closed, facts added;
- `AtB.stop`: a call of an entry for a failed allocation.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The block of `n` bytes that an allocation returned: none for a null pointer. -/
def mal (p : BitVec 64) (n : Nat) : List Blk := if p = 0 then [] else [(p, n)]

/-- The return directives of the code's calls of `malloc`. -/
def ownMallocs : List Nat := [14, 88, 113, 193, 234, 340, 527, 592, 636, 768, 1032, 1173, 1238, 1360, 1377, 1503]

/-- The return directives of its calls of `calloc`. -/
def ownCallocs : List Nat := [659]

/-- The 192 bytes from RSP, of a caller's frame: data memory that the runtime does not own. So a call of the runtime keeps them mapped. -/
def FrameOk [Kraken.Labels] (σ : RtState) (m : MachineData) : Prop :=
  (rspOf m).toNat + 192 ≤ 2 ^ 64 ∧
    ∀ i < 192, (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (rspOf m + BitVec.ofNat 64 i)

/-- **`malloc`'s contract at the code's own calls**, for the code at `k`: the call returns with a block, or the run is in `Stp`.
So a code that has this contract has no branch for a null pointer. -/
def MallocAt [Host] (Stp : MachineState → Prop) (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecTo Stp (Kraken.label! "malloc")
    (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m) ∧ FrameOk σ m ∧
      ∃ i ∈ ownMallocs, retOf m = Host.addrOf (k + i))
    fun m m' ↦ ((∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧
      m'.df = false) ∧ reg m' .rax ≠ 0

/-- **`calloc`'s contract at the code's own calls**, as `MallocAt`. -/
def CallocAt [Host] (Stp : MachineState → Prop) (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecTo Stp (Kraken.label! "calloc")
    (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m) ∧ FrameOk σ m ∧
      ∃ i ∈ ownCallocs, retOf m = Host.addrOf (k + i))
    fun m m' ↦ (CallocPost rt S σ m m' Host.refuses ∧ m'.df = false) ∧ reg m' .rax ≠ 0

/-- An address that is a multiple of `8`. -/
def Al8 (p : BitVec 64) : Prop := p.toNat % 8 = 0

end

public section

theorem mal_ne {p : BitVec 64} {n : Nat} (h : p ≠ 0) : mal p n = [(p, n)] := by
  unfold mal
  rw [ite_eq_right h]

variable [Host] {k nb p : Nat} {rt : Runtime} {S Sr lb lm : Nat} {σ0 σ : RtState} {rows : Vector Nat 6}
  {m0 : MachineData} {A B : Cut2} {bx bx' : (Nat → BitVec 64) → List Blk}
  {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
  {σs : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)}

/-- **A word that a cut knows.** -/
theorem AtB.word (hA : AtB k nb rt S σ0 m0 A bx P g st) {r o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ A.words)
    {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    UsizeAt st.data.dmem (off b o) (v.eval (A.envAt k g st.data)).toNat := by
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ ?_
  have h := hA.m.known _ hw i hi
  rwa [Env.base_eq (env := A.envAt k g st.data) hb, BitVec.ofNat_add, ← BitVec.add_assoc] at h

/-- **A word of a leaf's state.** -/
theorem leafWord (hm : Match (A.envAt k g st.data) Sy st'.data)
    {r o : Nat} {v : Sym} (hw : wordOk [] [] A.toCut A.toCut Sy ⟨r, o, 8, v⟩ = true) {b : BitVec 64} {n : Nat}
    (hb : (A.regions g)[r]? = some (b, n)) :
    UsizeAt st'.data.dmem (off b o) (v.eval (A.envAt k g st.data)).toNat := by
  have hv : GOk [] [] (A.envAt k g st.data) g := fun _ _ ↦ rfl
  obtain ⟨r', b', nA, hA', hr, -, hbase, hby⟩ := wordOk_bytes (d' := st.data)
    (ret' := (Host.addrOf (k + A.ret)).toBitVec) hv hm hw
  have hbb : b' = b := by
    rw [← hbase]
    exact Env.base_eq (env := A.envAt k g st.data) hb
  subst hbb
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ ?_
  have h := hby i hi
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h

/-- **Another cut at the same directive.** -/
theorem AtB.recut (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st) (hi : B.i = A.i)
    (hok : edgeOk2 σs A B p A.S [] = true) (hck : edgeCk nb A B σs p [] = true)
    (hH : ∀ σ, Held rt S σ0 m0 (bx g) (blks nb A g) (P g) σ st.data →
      Held rt S σ0 m0 (bx' (gOf σs (A.envAt k g st.data))) (blks nb B (gOf σs (A.envAt k g st.data)))
        (P' (gOf σs (A.envAt k g st.data))) σ st.data) :
    AtB k nb rt S σ0 m0 B bx' P' (gOf σs (A.envAt k g st.data)) st :=
  AtB.edge C hA hA.m (by rw [hi]; exact hA.pc) hok hck hH

theorem frame_eff {σ2 : RtState} {d2 : MachineData}
    (hp : RtPost rt Sr σ σ2 (fun _ ↦ False) st.data d2) :
    ProverX64V3Clmul.KeccakGkr.Frame rt σ σ2 (fun a ↦ scratch st.data Sr a ∨ InLim (A.envAt k g st'.data) [] a)
      (InRegions []) st.data d2 :=
  (ProverX64V3Clmul.KeccakGkr.Frame.of_post hp).mono (fun _ h ↦ .inl h) fun _ h ↦ h.elim

/-- At a call of the body the frame is there. -/
theorem Held.frameOk {bx pad : List Blk} {Q : DataMem → Prop} {d : MachineData} (C : Ctx rt S σ0 lb lm rows m0)
    (H : Held rt S σ0 m0 bx pad Q σ d) (hsp : rspOf d = base m0) : FrameOk σ d := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  have hf : fsz = 912 := rfl
  refine ⟨by rw [hsp, h4]; omega, fun i hi ↦ ?_⟩
  have hn := (C.stack_byte (a := rspOf d + BitVec.ofNat 64 i) (by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h1 h2, hsp, BitVec.toNat_add, h4, BitVec.toNat_ofNat]
    omega)).2.1
  refine ⟨?_, fun h ↦ hn (H.own h)⟩
  by_contra hc
  exact hn (H.none_now (by simpa using hc))

/-- **A call of `malloc` for `sz` bytes**, its result the ghost `j`: the block is new. -/
theorem AtB.alloc (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) {Stp : MachineState → Prop} (hmal : MallocAt Stp k rt Sr)
    (hi : B.i ∈ ownMallocs) (hSr : Sr + fsz ≤ S)
    {j sz : Nat} (hok : callOk2 σs [(.rax, j)] [] A B B.rs.length Sy lim [] [] = true)
    (hck : callCk nb A B σs [(.rax, j)] [] Sy lim [] = true) (hrdi : Sy.reg .rdi = some (.lit sz))
    (hsz : 8 ≤ sz) (hsz' : sz < 2 ^ 63)
    (hbl : ∀ d2, (bx' (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) ++
      blks nb B (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)).Perm (bx g ++ blks nb A g))
    (hin : ∀ d2, ∀ b ∈ bx g, b ∈ bx' (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2))
    (hP : ∀ d2 d, let g' := gC σs [(.rax, j)] [] (A.envAt k g st.data) d2
      (g' j ≠ 0 ∧ Al8 (g' j)) → P g d → P' g' d) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ (∃ g', AtB k nb rt S σ0 m0 B (fun g ↦ mal (g j) sz ++ bx' g) P' g' st2) ∨ Stp st2) st1 := by
  have hr1 : (reg st1.data .rdi).toNat = sz := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    exact Nat.mod_eq_of_lt (by omega)
  refine AtB.call (Stp := Stp) C hA hm hpc hmal hok hck hSr
    (fun σ H hrt hsp ↦ ⟨⟨hrt, by omega, (by call_rule H.df)⟩, H.frameOk C hsp, _, hi, hpc.2⟩) (bx' := fun g ↦ mal (g j) sz ++ bx' g) (P' := P')
    fun σ d2 H hsp hq ↦ ?_
  obtain ⟨⟨⟨σ2, hpost, hres, hhole⟩, hdf⟩, hnz⟩ := hq
  rw [hr1] at hres
  have hrt := H.rtPre C hsp hSr
  have hgj : gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax := by
    unfold gC
    simp only [List.find?_cons_of_pos, beq_self_eq_true]
  have hE : ∀ came : List Blk, σ2.live.Perm (came ++ σ.live) → (∀ b ∈ came, ∀ a, InRange b.1 b.2 a →
      σ.own a ∨ (st1.data.dmem.get? a).isNone) →
      Eff rt Sr σ σ2 (InLim (A.envAt k g st.data) []) [] came st1.data d2 := fun came h1 h2 ↦
    ⟨frame_eff hpost, hpost.1.1, hdf, hhole, ⟨σ.live, .rfl, h1⟩, fun b hb a ha ↦
      (h2 b hb a ha).imp_right .inl⟩
  have hPd : (∀ a, InRegions (bx g ++ blks nb A g) a → ¬ InLim (A.envAt k g st.data) [] a →
      d2.dmem.get? a = st1.data.dmem.get? a) → Al8 (reg d2 .rax) →
      ∀ d' : DataMem, (∀ a, InRegions ((fun g ↦ mal (g j) sz ++ bx' g)
        (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) a → d'.get? a = d2.dmem.get? a) →
        P' (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) d' := fun hs hal d' hd' ↦ by
    refine hP d2 d' (by rw [hgj]; exact ⟨hnz, hal⟩) (H.box d' fun a ha ↦ ?_)
    obtain ⟨b, hb, hba⟩ := ha
    exact (hd' a ⟨b, List.mem_append_right _ (hin d2 b hb), hba⟩).trans
      (hs a ⟨b, List.mem_append_left _ hb, hba⟩ fun ⟨_, h, _⟩ ↦ nomatch h)
  rcases hres with ⟨h0, hl⟩ | ⟨h0, hh, hal, hl⟩
  · exact absurd h0 hnz
  · refine ⟨σ2, [], [(reg d2 .rax, sz)], bx g ++ blks nb A g, hE _ (by rw [hl]; exact .rfl) (fun b hb a ha ↦ ?_),
      (fun _ h ↦ nomatch h), .rfl, ?_, fun hs ↦ hPd hs (hal 3 (by decide) (by omega))⟩
    · rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      exact (hh.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id
    · simp only [hgj, mal_ne h0, List.append_assoc, List.cons_append]
      exact (hbl d2).cons _

/-- **A failed allocation**: a leaf at one of its entries, `raw_vec::handle_error` with a nonzero RDI. -/
theorem allocStop_of {l : Label} {i : Nat} {env : Env} (hm : Match env Sy st'.data)
    (hpc : Stop.Ok env k st' (.call l i))
    (h : l = handleAllocErrorLabel ∨ l = rawVecHandleErrorLabel ∧ Sy.reg .rdi = some (.lit 8)) (href : Host.refuses) : AllocStop st' := by
  refine ⟨?_, href⟩
  rcases h with rfl | ⟨rfl, hr⟩
  · exact .inl hpc.1
  · refine .inr ⟨hpc.1, ?_⟩
    rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hr]
    show BitVec.ofNat 64 8 ≠ 0
    decide

/-- The branch on a null pointer. -/
theorem null_test {env : Env} (x : Sym) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = b) : (x.eval env = 0) ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq]
  exact Iff.rfl

/-- **The cause at a null test**: a null pointer that `P` says something about is an answer of the library. -/
theorem null_ghost {k nb : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {A : Cut2} {bx : (Nat → BitVec 64) → List Blk}
    {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState} {j : Nat} (hA : AtB k nb rt S σ0 m0 A bx P g st)
    (hP : ∀ {d}, P g d → g j = 0 → Host.refuses)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval (A.envAt k g st.data) = true) : Host.refuses :=
  let ⟨_, H⟩ := hA.p
  hP (H.box _ fun _ _ ↦ rfl) ((null_test (.var j) h).2 rfl)

end

#guard_axioms AtB.alloc

end ProverAsm.Bus.X64.LayoutOf.Body
