module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldMalloc
public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldGrow
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold` meets its contract (x86-64)

- `edgeN`: from `lC` after `None`, the `Vec` moved to `out`, the return.
- `loop_run`: from the loop's head with `L` entries stored, by induction on the entries left.
- `fold_spec`: the contract `FoldSpec`, from `fold`'s code, its iterator's (`next_spec`), `do_reserve_and_handle`'s and
  `finish_grow`'s, and the allocator's contracts.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre FoldPost FoldSpec Area item pairAt FmAt NextSpec)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 : MachineData} {L : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **`fold` has returned** with its postcondition. -/
@[expose] def Ret (rt : Runtime) (S : Nat) (σ : RtState) (tab : List E) (c : E) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FoldPost rt S σ tab c m0 st.data

/-- **From `lC` after the last entry**: the `Vec` moved to `out`, the return. -/
theorem edgeN (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hlt : ¬ L < N tab) (hA : AtF k S σ m0 lC (PL rt S σ m0 T cp tab c L) g st) :
    Eventually (step1 Host.exe) (Ret rt S σ tab c m0) st := by
  have hPL := hA.p
  obtain ⟨hL, hP⟩ := hPL
  obtain ⟨hLN, htag⟩ := hP.resolve_left fun h ↦ hlt h.1
  have hn := hpre.nums
  have hR : AtF k S σ m0 lN (PL rt S σ m0 T cp tab c L) g st := by
    refine At2.refine hA fun w hw ↦ ?_
    rcases List.mem_cons.mp (show w ∈ (⟨0, 200, 8, .lit 0⟩ : Write) :: loopWords from hw) with rfl | h
    · exact .inr (lit_word hA (j := 27) (by decide) htag)
    · exact .inl (List.mem_append_right _ h)
  let E := lN.envAt k g st.data
  have hv : E.vars = g := rfl
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := base_regs rfl hA.fixed hL.labs
  have hr1 : E.regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  refine At2.walk hp hR wN ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hok, hmem⟩ := ok_n
  obtain ⟨h1, h2, h3, -⟩ := hR.exit hm hpc hok
  have hw : writesWithin wN.S0 (lim0 ++ [(1, 0, 24)]) = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hso := hm.sameOutside_within hR.wf hw
  have hW : ∀ p, InLim E (lim0 ++ [(1, 0, 24)]) p → W S m0 p := fun p hp ↦ by
    rcases inLim_append.mp hp with hp | ⟨q, hq, b, sz, hb, h4, h5⟩
    · exact inLim_W hn (l := []) hreg (by simp [lim0]) hp
    · rw [List.mem_singleton] at hq
      subst hq
      rw [hr1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      refine .inr ?_
      rw [inRange_num rfl hpre.out.2.1]
      exact ⟨by simpa using h4, h5⟩
  have hrun : Run rt S σ m0 [(g 19, 24 * (g 20).toNat)] st1.data :=
    Run.step hpre hL.run (hm.kept_ro hR.wf) hso fun p hp ↦ .inl (hW p hp)
  have hL1 := hL.keep hpre (fun _ _ _ ↦ rfl) (hm.df.trans hL.df) hrun hso hW
  have hbw : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 1 (o + i) wN.S0.mem = some (v, i)) →
      o + 8 ≤ 24 → WordAt st1.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
    fun o v hf ho ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hr1 ho hf)
  have w0 := hbw 0 (.var 20) (by rw [hmem]; decide) (by decide)
  have w8 := hbw 8 (.var 19) (by rw [hmem]; decide) (by decide)
  have w16 := hbw 16 (.var 23) (by rw [hmem]; decide) (by decide)
  simp only [BitVec.add_zero] at w0
  have hlen : (Sym.eval E (.var 23)).toNat = N tab := by
    show (g 23).toNat = _
    have := N_few hpre
    rw [hL.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLN]
  rw [hlen] at w16
  obtain ⟨-, -, h56, -⟩ := hrun.block (List.mem_singleton_self _)
  obtain ⟨σ', hf, hbl, hnew, hal⟩ := hrun
  obtain ⟨hlv, hborn⟩ := hbl _ (List.mem_singleton_self _)
  simp only at h56
  refine .done _ ⟨h1, h2, saved_rt σ.own h3 fun _ h ↦ h, hL1.df, σ', g 20, g 19, hf.frame, w0, w8, w16,
    (Nat.le_of_eq hLN.symm).trans hL.cap, by omega, fun i hi ↦ ?_, hlv, hborn, hf.live, fun b hb ↦ (hnew b hb).imp_right List.mem_singleton.mp,
    hal _ (List.mem_singleton_self _), hf.hole⟩
  rw [foldSlots_getD hi]
  exact hL1.ents i (by rw [hLN]; exact hi)

/-- **The loop** from its head with `L` entries stored: the return, or a refused allocation. -/
theorem loop_run (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hnext : NextSpec) (hres : ReserveKgAbort rt S) : ∀ (n L : Nat) (g : Nat → BitVec 64) (st : MachineState), N tab - L = n →
    AtF k S σ m0 hC (PH rt S σ m0 T cp tab c L) g st →
    Eventually (step1 Host.exe) (fun st' ↦ Ret rt S σ tab c m0 st' ∨ AllocAbort st') st := by
  intro n
  induction n with
  | zero =>
    intro L g st hn hA
    refine Eventually.bind (edgeH hpre hp hnext hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    exact (edgeN hpre hp (by omega) h1).mono fun _ h ↦ .inl h
  | succ n ih =>
    intro L g st hn hA
    have hlt : L < N tab := by omega
    have hS : ∀ g st, AtF k S σ m0 sC (PS rt S σ m0 T cp tab c L) g st →
        Eventually (step1 Host.exe) (fun st' ↦ Ret rt S σ tab c m0 st' ∨ AllocAbort st') st := fun g st h ↦
      Eventually.bind (edgeS hpre hp h) fun st1 ⟨g1, h1⟩ ↦ ih (L + 1) g1 st1 (by omega) h1
    refine Eventually.bind (edgeH hpre hp hnext hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine Eventually.bind (edgeL hpre hp hres hlt h1) fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩ | h2
    · exact hS g2 st2 h2
    · exact Eventually.bind (edgeR hpre hp h2) fun st3 ⟨g3, h3⟩ ↦ hS g3 st3 h3
    · exact .done _ (.inr h2)

/-- **`slot_sumcheck`'s `fold` meets its contract**: it returns the folded slots in a `Vec`, or stops at a refused
allocation. -/
theorem fold_spec {kn kr kf Sr : Nat} (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hpn : Placed KeccakGkr.Closure0Closure0Next.code kn) (hpr : Placed ProverX64V3Clmul.Std.AllocGlobal4.code kr)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 96 ≤ S) : FoldSpec rt S σ T cp tab c := by
  intro m0 hpre
  rw [show Kraken.label! KeccakGkr.SlotSumcheckClosure0.entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hnext : NextSpec := Next.next_spec hpn
  have hres := reserveKg_of hpr hpf hmal hre hS
  refine Eventually.bind (edgeEntry hpre hp hnext) fun st1 ⟨g1, h1⟩ ↦ ?_
  refine Eventually.bind (edgeF hpre hp hmal (by omega) h1) fun st2 ⟨g2, h2⟩ ↦ ?_
  refine Eventually.bind (edgeM hpre hp h2) fun st3 h3 ↦ ?_
  rcases h3 with ⟨g3, h3⟩ | h3
  · exact Eventually.bind (edgeB hpre hp h3) fun st4 ⟨g4, h4⟩ ↦ loop_run hpre hp hnext hres _ 1 g4 st4 rfl h4
  · exact .done _ (.inr h3)

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

#guard_axioms ProverX64V3Clmul.KeccakGkr.SlotFold.Fold.fold_spec
