module

public import ProverX64V3Clmul.Ntt.HandOver.Own
public import ProverX64V3Clmul.Ntt.HandOver.Walks
public import NativeRustcX64.KeccakF.Inv
import ProverAsm.Heavy

/-!
# `hand_over`'s closure: its first and its last instructions

For any step relation `tr`, as in `Own`.

- `entry_walk`: from the closure's entry to the head of the claim's first task: the three pushes, and the loop's
  registers.
- `exit_walk`: from the loop's exit to the closure's return: the three registers back.
- `PushedAt`: the pushed registers in the frame, `8` to `32` bytes above its base.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0 (code)

@[expose] public section

/-- RBX, R14 and R15 of `r` in the frame at `F`. -/
def PushedAt (F : BitVec 64) (r : Reg64 → BitVec 64) (d : DataMem) : Prop :=
  KeccakF.WordAt d (F + 8#64) (r .rbx) ∧ KeccakF.WordAt d (F + 16#64) (r .r14) ∧
    KeccakF.WordAt d (F + 24#64) (r .r15)

/-- The closure's entry: the frame (40 bytes from `F`), the word at RDI. -/
def entryEnvAt (m : MachineData) (F env : BitVec 64) : Env :=
  { Env.ofMachine m [(F, 40), (env, 8)] with roRegions := [1] }

end

public section

theorem PushedAt.of_agree {F : BitVec 64} {r : Reg64 → BitVec 64} {d d' : DataMem} (hp : PushedAt F r d)
    (he : ∀ i, 8 ≤ i → i < 32 → d'.get? (F + BitVec.ofNat 64 i) = d.get? (F + BitVec.ofNat 64 i)) :
    PushedAt F r d' := by
  have w : ∀ o, 8 ≤ o → o + 8 ≤ 32 → ∀ v, KeccakF.WordAt d (F + BitVec.ofNat 64 o) v →
      KeccakF.WordAt d' (F + BitVec.ofNat 64 o) v := fun o h1 h2 v hv ↦
    ProverX64V3Clmul.Runtime.BytesAt.of_same hv fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [Sym.addr_add, he _ (by omega) (by omega)]
  exact ⟨w 8 (by decide) (by decide) _ hp.1, w 16 (by decide) (by decide) _ hp.2.1,
    w 24 (by decide) (by decide) _ hp.2.2⟩

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **After the closure's pushes**, at the loop's head: the tasks `lo` to `hi` and the environment's words `e` in their
registers, the entry's registers of `m` in the frame, and memory changed only there. -/
structure Entered (k : Nat) (F e : BitVec 64) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  rsp : reg st.data .rsp = F + 8#64
  lo : reg st.data .r14 = reg m .rsi
  hi : reg st.data .rbx = reg m .rdx
  re : reg st.data .r15 = e
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st.data r = reg m r
  pushed : PushedAt F (reg m) st.data.dmem
  same : SameOutside m.dmem st.data.dmem fun p ↦ F.toNat + 8 ≤ p.toNat ∧ p.toNat < F.toNat + 32
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- **From the closure's entry to the first task's head.** -/
theorem entry_walk (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) {m : MachineData}
    {F env e : BitVec 64} (hF : rspOf m = F + 32#64) (hFn : F.toNat + 40 ≤ 2 ^ 64) (hfm : Mapped m.dmem F 40)
    (hem : Mapped m.dmem env 8) (hen : NoWrap env 8) (hap : ∀ i < 40, ¬ InRange env 8 (F + BitVec.ofNat 64 i))
    (hrdi : reg m .rdi = env) (he : UsizeAt m.dmem env e.toNat) (hlt : (reg m .rsi).toNat < (reg m .rdx).toNat)
    (hRd : ∀ i < 40, Rd (F + BitVec.ofNat 64 i)) (hRe : ∀ i < 8, Rd (env + BitVec.ofNat 64 i))
    (hWr : ∀ i < 40, Wr (F + BitVec.ofNat 64 i)) : Eventually tr (Entered k F e m) ⟨m, Host.addrOf (k + 0)⟩ := by
  have hro : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entryEnvAt m F env).regions[r]? = some (b, n) →
      r ∉ (entryEnvAt m F env).roRegions → r = 0 ∧ F = b ∧ 40 = n := fun r b n h1 hr ↦ by
    change [(F, 40), (env, 8)][r]? = some (b, n) at h1
    change r ∉ [1] at hr
    have hr2 := (List.getElem?_eq_some_iff.mp h1).1
    simp only [List.mem_singleton, List.length_cons, List.length_nil] at hr hr2
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
    exact ⟨rfl, h1⟩
  have hwf : (entryEnvAt m F env).WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, by unfold NoWrap; exact hFn⟩, ⟨hem, hen⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := hro r b n h1 hr
    change [(F, 40), (env, 8)][r']? = some (b', n') at h2
    have hr2 := (List.getElem?_eq_some_iff.mp h2).1
    simp only [List.length_cons, List.length_nil] at hr2
    obtain rfl : r' = 1 := by omega
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact apart_of_ne hFn (by decide) (by decide) fun i hi j hj h ↦ hap i hi (h ▸ inRange_add' hj)
  have hm : Match (entryEnvAt m F env) entryS m :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by
      show rspOf m = F + BitVec.ofInt 64 32
      rw [hF]; rfl, by
      show reg m .rdi = env + BitVec.ofInt 64 0
      rw [hrdi]; exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hrbx, hr14, hr15, hrsp, hrbp, hr12, hr13, hmem⟩ := entry_ok
  refine Cfg.walk_thenR hlift hp wEntry hwf ⟨trivial, trivial, trivial⟩ (fun r b n h1 ↦ ?_) (fun r b n h1 hr ↦ ?_) rfl
    hm
    ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ .done _ ?_, trivial⟩
  · have h2 : (b, n) ∈ [(F, 40), (env, 8)] := List.mem_of_getElem? h1
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hRd
    · exact hRe
  · obtain ⟨-, rfl, rfl⟩ := hro r b n h1 hr
    exact hWr
  · -- The claim is not empty.
    exfalso
    have := hc1.1
    change (!CmpOp.apply .ult .W64 (reg m .rsi) (reg m .rdx)) = true at this
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this hlt
  · have hw : ∀ o (r : Reg64), o + 8 ≤ 40 → firstOverlap 0 o 8 wEntry.S1.mem = some ⟨0, o, 8, .reg r⟩ →
        KeccakF.WordAt st1.data.dmem (F + BitVec.ofNat 64 o) (reg m r) := fun o r ho hf ↦
      KeccakF.wordAt_write hm1 (r := 0) (b := F) (sz := 40) rfl ho hf
    refine ⟨hpc1, (hm1.regs _ _ hrsp).trans rfl, hm1.regs _ _ hr14, hm1.regs _ _ hrbx, ?_, fun r hr ↦ ?_,
      ⟨hw 8 .rbx (by decide) (by rw [hmem]; rfl), hw 16 .r14 (by decide) (by rw [hmem]; rfl),
        hw 24 .r15 (by decide) (by rw [hmem]; rfl)⟩, fun p hp' ↦ ?_, hm1.kept_ro hwf, hm1.df⟩
    · refine (hm1.regs _ _ hr15).trans ?_
      show (entryEnvAt m F env).load 1 0 8 = e
      rw [load_usize (by rw [add_ofNat_zero]; exact he), ofNat_toNat']
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hm1.regs _ _ hrbp
      · exact hm1.regs _ _ hr12
      · exact hm1.regs _ _ hr13
    · refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' ?_
      rw [hmem] at hw
      have hw0 : w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 32 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> decide
      rw [hw0.1] at hb
      change [(F, 40), (env, 8)][0]? = some (b, sz) at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      change F.toNat + w.off ≤ p.toNat at h1
      change p.toNat < F.toNat + w.off + w.n at h2
      show F.toNat + 8 ≤ p.toNat ∧ p.toNat < F.toNat + 32
      omega

/-- **After the closure's return**, entered at `m`, from `d` at the loop's exit: the return to `m`'s caller, the
callee-saved registers of `m`, and `d`'s memory. -/
structure Returned (m d : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  regs : ∀ r, calleeSaved r = true → reg st.data r = reg m r
  mem : st.data.dmem = d.dmem
  df : st.data.df = d.df

/-- **From the loop's exit to the closure's return.** -/
theorem exit_walk (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) {m : MachineData}
    {F : BitVec 64} (hF : rspOf m = F + 32#64) (hFn : F.toNat + 40 ≤ 2 ^ 64) {st : MachineState}
    (hfm : Mapped st.data.dmem F 40) (hpc : st.pc = Host.addrOf (k + 64)) (hrsp : reg st.data .rsp = F + 8#64)
    (hregs : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st.data r = reg m r) (hpush : PushedAt F (reg m) st.data.dmem)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j))
    (hRd : ∀ i < 40, Rd (F + BitVec.ofNat 64 i)) (hWr : ∀ i < 40, Wr (F + BitVec.ofNat 64 i)) :
    Eventually tr (Returned m st.data) st := by
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (Env.ofMachine st.data [(F, 40)]).regions[r]? = some (b, n) →
      F = b ∧ 40 = n := fun r b n h1 ↦ by
    have h2 := List.mem_singleton.mp (List.mem_of_getElem? (show [(F, 40)][r]? = some (b, n) from h1))
    exact Prod.mk.inj h2.symm
  have hwf : (Env.ofMachine st.data [(F, 40)]).WF :=
    Env.wf_of ⟨⟨hfm, by unfold NoWrap; exact hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(F, 40)]) site.retS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = F + BitVec.ofInt 64 8
      exact hrsp, trivial⟩ trivial trivial trivial
  have hload : ∀ o v, KeccakF.WordAt st.data.dmem (F + BitVec.ofNat 64 o) v →
      (Env.ofMachine st.data [(F, 40)]).load 0 o 8 = v := fun o v hv ↦ KeccakF.load_of_wordAt hv
  have hj : ∀ j, rspOf m + BitVec.ofNat 64 j = F + BitVec.ofNat 64 (32 + j) := fun j ↦ by
    rw [hF]; exact Sym.addr_add F 32 j
  obtain ⟨hrbx, hr14, hr15, hrsp4, hrbp, hr12, hr13, hmem⟩ := exit_ok
  refine Cfg.walk_thenR hlift hp wExit hwf.toWFRo ⟨trivial, trivial⟩ (fun r b n h1 ↦ ?_) (fun r b n h1 _ ↦ ?_) hpc hm
    ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ .done _ ⟨?_, ?_, fun r hr ↦ ?_, hm4.dmem_eq hwf hmem, hm4.df⟩, trivial⟩
  · obtain ⟨rfl, rfl⟩ := hreg r b n h1
    exact hRd
  · obtain ⟨rfl, rfl⟩ := hreg r b n h1
    exact hWr
  · rw [hpc4]
    show Int64.ofBitVec ((Env.ofMachine st.data [(F, 40)]).load 0 32 8) = _
    refine ret_load (by rw [hF]; rfl) hret fun j hj8 ↦ ?_
    rw [← hret j hj8, hj]
    exact hfm (32 + j) (by omega)
  · show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hrsp4, hF]
    show F + BitVec.ofInt 64 40 = _
    rw [BitVec.add_assoc]; rfl
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm4.regs _ _ hrbx).trans (hload 8 _ hpush.1)
    · exact (hm4.regs _ _ hrbp).trans (hregs .rbp (by simp))
    · exact (hm4.regs _ _ hr12).trans (hregs .r12 (by simp))
    · exact (hm4.regs _ _ hr13).trans (hregs .r13 (by simp))
    · exact (hm4.regs _ _ hr14).trans (hload 16 _ hpush.2.1)
    · exact (hm4.regs _ _ hr15).trans (hload 24 _ hpush.2.2)

end

end

#guard_axioms entry_walk
#guard_axioms exit_walk

end ProverX64V3Clmul.Ntt.HandOver
