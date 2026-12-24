module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.EntryExec
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Contract
public import ProverX64V3Clmul.KeccakGkr.Skip.Entry

/-!
# The closure's entry: the prologue and `__tls_get_addr` (x86-64)

From the closure's entry `m`, RSP `r` (`8` modulo `16`): the six pushes from `r - 48`, the frame's
base `frm m` (`r - 48` aligned down to `32`, less `10752`), between `10808` and `10824` below `r`,
the stack probe's two stores, and the call of `__tls_get_addr` on `WORKER_ID`'s `tls_index` with
RSP `frm m - 8`.

- `frm_toNat`: the frame's place.
- `entry_run`: from the entry to `b1`, after `__tls_get_addr`, with the runtime's effect a `Frame`
  on the entry's stack.

The pushes are `Skip.Saves`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_writes Frame.of_post scratchRet_iff scratch_iff
  not_isNone_of_isSome)
open ProverX64V3Clmul.KeccakGkr.Skip (M32 tlsldL Saves toNat_and_m32 written_in mapped_congr'
  apart_of_not_inRange stk_mapped)
open ProverX64V3Clmul.Pool (exec_at_ro)

@[expose] public section

/-- The frame's base: `RSP - 48` aligned down to `32`, less `10752`. -/
def frm (m : MachineData) : BitVec 64 := ((rspOf m - 48#64) &&& BitVec.ofNat 64 M32) - 10752#64

end

public section

/-- **The frame's place**: `32`-aligned, `10808` or `10824` bytes below the entry's RSP. -/
theorem frm_toNat {m : MachineData} (h : 10832 ≤ (rspOf m).toNat) (hal : (rspOf m).toNat % 16 = 8) :
    (frm m).toNat % 32 = 0 ∧ (frm m).toNat + 10808 ≤ (rspOf m).toNat ∧
      (rspOf m).toNat ≤ (frm m).toNat + 10824 := by
  have h48 : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
  have hm := toNat_and_m32 (rspOf m - 48#64)
  rw [h48] at hm
  have hf : (frm m).toNat = (rspOf m).toNat - 48 - ((rspOf m).toNat - 48) % 32 - 10752 := by
    unfold frm
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; simp; omega), hm]
    simp
  omega

variable [Host] {k : Nat}

theorem b0_at (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by decide)

/-- **The closure's entry, to `b1`**: the prologue and `__tls_get_addr` on `WORKER_ID`'s
`tls_index`, which returns `tb`. RSP the frame's base, RBX the view, R15 the closure, R14 the
claim's start, R12 its end, RBP the pushed RBP's address, R13 kept; the pushes in place; the
runtime's effect a `Frame` from the entry on its stack, the live blocks unchanged. -/
theorem entry_run (hp : Placed code k) {rt : Runtime} {S S' : Nat} {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hS : partFrame + S' ≤ S) {E : PartEnv} {σ : RtState} {m : MachineData}
    (hst : StackOk m S) (hal : (rspOf m).toNat % 16 = 8) (hrdi : reg m .rdi = E.env)
    (hview : WordAt m.dmem E.env 8 E.view.toNat) (henvM : Mapped m.dmem E.env 16)
    (henvN : NoWrap E.env 16) (htlsM : Mapped m.dmem E.tlsIndex 16) (htlsN : NoWrap E.tlsIndex 16)
    (htls8 : WordAt m.dmem (E.tlsIndex + 8#64) 8 0)
    (htlsL : E.tlsIndex = (Kraken.label! tlsldL).toBitVec)
    (hJ : ∀ p, scratchRet m S p → ¬ InRange E.env 16 p ∧ ¬ InRange E.tlsIndex 16 p)
    (hoff : ∀ p, scratchRet m S p → ¬ σ.own p ∧ GotApart p 1)
    (hrt : RtAt rt σ m.dmem) (hdf : m.df = false) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧
      rspOf st.data = frm m ∧ reg st.data .rbx = E.view ∧ reg st.data .r15 = E.env ∧
      reg st.data .r14 = reg m .rsi ∧ reg st.data .r12 = reg m .rdx ∧ reg st.data .rax = tb ∧
      reg st.data .rbp = rspOf m - 8#64 ∧ reg st.data .r13 = reg m .r13 ∧ Saves m st.data.dmem ∧
      st.data.df = false ∧
      ∃ σ', Frame rt σ σ' (scratch m S) (fun _ ↦ False) m st.data ∧ σ'.live = σ.live)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hS' : 10832 + S' ≤ S := hS
  have hS0 := hst.1
  have htop := hst.2.1
  obtain ⟨hF32, hF1, hF2⟩ := frm_toNat (m := m) (by omega) hal
  set F := frm m with hFdef
  set G := F - 8#64 with hGdef
  have hG : G.toNat = F.toNat - 8 := by rw [hGdef]; bv_omega
  have hr48 : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  -- The frame and the pushes are the entry's stack.
  have hscr : ∀ p, InRange G ((rspOf m).toNat - G.toNat) p → scratchRet m S p := fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    rw [scratchRet_iff (by omega) htop]
    omega
  have hpre : RtPre rt S σ m := ⟨hst, hrt.1, hrt.2.1, fun p hp ↦ (hoff p hp).1, hrt.2.2,
    fun l hl i hi hp ↦ (hoff _ hp).2 l hl i hi (by simp [InRange])⟩
  -- `b0`: the pushes, the frame, the closure's words.
  let ret0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let env0 : Env := { Env.ofMachine m [(rspOf m - 48#64, 48), (G, 10760), (E.env, 16)] (fun _ ↦ 0) ret0 with
    roRegions := [2] }
  have hapE : ∀ {a : BitVec 64} {n : Nat}, a.toNat + n ≤ 2 ^ 64 → 0 < n →
      (∀ p, InRange a n p → InRange G ((rspOf m).toNat - G.toNat) p) → Apart a n E.env 16 :=
    fun ha hn hsub ↦ apart_of_not_inRange ha hn (by decide) fun i hi h ↦
      (hJ _ (hscr _ (hsub _ h))).1 (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  have hpushIn : ∀ p, InRange (rspOf m - 48#64) 48 p → InRange G ((rspOf m).toNat - G.toNat) p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hr48] at h
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  have hfrIn : ∀ p, InRange G 10760 p → InRange G ((rspOf m).toNat - G.toNat) p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h ⊢
    omega
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨stk_mapped hst (a := rspOf m - 48#64) (n := 48) (by omega) (by omega),
      show NoWrap (rspOf m - 48#64) 48 by unfold NoWrap; omega⟩,
      ⟨stk_mapped hst (a := G) (n := 10760) (by omega) (by omega),
      show NoWrap G 10760 by unfold NoWrap; omega⟩, ⟨henvM, henvN⟩, trivial⟩ ?_
    intro i i' b b' n n' hro hne h1 h2
    have hi : i < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hi' : i' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hi2 : i ≠ 2 := by simp only [env0, List.mem_singleton] at hro; exact hro
    rcases (show (i = 0 ∧ i' = 1) ∨ (i = 0 ∧ i' = 2) ∨ (i = 1 ∧ i' = 0) ∨ (i = 1 ∧ i' = 2) by omega)
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [env0, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    · unfold Apart; omega
    · exact hapE (by omega) (by decide) hpushIn
    · unfold Apart; omega
    · exact hapE (by omega) (by decide) hfrIn
  have h0 : BitVec.ofInt 64 0 = 0#64 := hz 0
  have hA : ∀ (c N : Nat), c + N = 10760 →
      ((rspOf m - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 c =
        G + BitVec.ofInt 64 N := fun c N hcN ↦ by
    rw [h0, BitVec.add_zero, hz N, hGdef, hFdef]
    unfold frm
    generalize (rspOf m - 48#64) &&& BitVec.ofNat 64 M32 = X
    bv_omega
  have hsub : ∀ (X : BitVec 64) (a b : Nat), a + b < 2 ^ 64 →
      X - BitVec.ofNat 64 a - BitVec.ofNat 64 b = X - BitVec.ofNat 64 (a + b) := fun X a b h ↦ by
    bv_omega
  have hm0 : Match env0 e0S m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show rspOf m = rspOf m - 48#64 + BitVec.ofInt 64 48
      rw [show BitVec.ofInt 64 48 = 48#64 from hz 48]
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .rdi = E.env + BitVec.ofInt 64 0
      rw [h0, BitVec.add_zero, hrdi]
    · exact hA 4064 6696 rfl
    · show ((rspOf m - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 4064 -
        BitVec.ofNat 64 4096 = G + BitVec.ofInt 64 2600
      rw [hsub _ _ _ (by decide)]
      exact hA _ _ rfl
    · show ((rspOf m - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 4064 -
        BitVec.ofNat 64 4096 - BitVec.ofNat 64 2592 = G + BitVec.ofInt 64 8
      rw [hsub _ _ _ (by decide), hsub _ _ _ (by decide)]
      exact hA _ _ rfl
    · show ((rspOf m - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 4064 -
        BitVec.ofNat 64 4096 - BitVec.ofNat 64 2592 - BitVec.ofNat 64 8 = G + BitVec.ofInt 64 0
      rw [hsub _ _ _ (by decide), hsub _ _ _ (by decide), hsub _ _ _ (by decide)]
      exact hA _ _ rfl
  obtain ⟨hx0, hmem0, hrsp0, hrbx0, hrdi0, hrbp0, hr120, hr140, hr150, hkeep0⟩ := q0_out
  refine exec_at_ro (b0_at hp) q0.run hwf0 (fun _ _ ↦ rfl) rfl hm0 fun st3 hm3 hpc3 ↦ ?_
  rw [hx0] at hpc3
  have hrsp3 : rspOf st3.data = G := by
    show reg st3.data .rsp = G
    rw [NativeRustcX64.reg, hm3.regs .rsp _ hrsp0]
    show ((rspOf m - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 4064 -
      BitVec.ofNat 64 4096 - BitVec.ofNat 64 2592 - BitVec.ofNat 64 8 = G
    rw [hsub _ _ _ (by decide), hsub _ _ _ (by decide), hsub _ _ _ (by decide), hA (4064 + 4096 + 2592 + 8) 0 rfl, h0,
      BitVec.add_zero]
  have hk13 : Kept m.dmem st3.data.dmem := hm3.kept_ro hwf0
  -- Memory at the call: changed only in the frame and the pushes.
  have hs13 : SameOutside m.dmem st3.data.dmem (InRange G ((rspOf m).toNat - G.toNat)) := by
    intro p hp
    refine hm3.get?_mem0_ro hwf0 fun hW ↦ hp ?_
    obtain ⟨w, hw, b, sz, hb, hin⟩ := written_in (fun w hw b sz hb ↦ by
      rw [hmem0] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [env0, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨-, rfl⟩ := hb <;> decide) hW
    rw [hmem0] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [env0, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    all_goals first | exact hfrIn _ hin | exact hpushIn _ hin
  have hreg3 : ∀ x v, q0.out.reg x = some v → reg st3.data x = v.eval env0 := fun x v h ↦
    hm3.regs x v h
  have hrdi3 : reg st3.data .rdi = E.tlsIndex := by
    rw [hreg3 _ _ hrdi0, htlsL]
    rfl
  -- `__tls_get_addr`: its stack below the frame, inside the entry's.
  have hpre3 : RtPre rt S' σ st3.data := by
    have hG' : rspOf m - BitVec.ofNat 64 ((rspOf m).toNat - G.toNat) = G := by bv_omega
    refine RtPre.of_push (j := (rspOf m).toNat - G.toNat) ?_ ?_ hk13 (by rw [hG']; exact hs13)
    · refine ⟨StackOk.mono hst (by omega), hrt.1, hrt.2.1, fun p hp ↦ (hoff p ?_).1, hrt.2.2,
        fun l hl i hi hp ↦ (hoff (gotAddr l + BitVec.ofNat 64 i) ?_).2 l hl i hi (by simp [InRange])⟩
      · rw [scratchRet_iff (by omega) htop] at hp ⊢; omega
      · rw [scratchRet_iff (by omega) htop] at hp ⊢; omega
    · rw [hrsp3]
      bv_omega
  have hspec := ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ
  have hdf3 : st3.data.df = false := hm3.df.trans hdf
  refine call_then hpc3 hspec ⟨hpre3, by rw [hrdi3]; exact mapped_congr' hk13 htlsM,
    by rw [hrdi3]; exact htlsN, hdf3⟩ fun st4 hpc4 hrsp4 ⟨⟨σ', hpost, hkl, hrax⟩, hdf4⟩ ↦ ?_
  have hsv4 := hpost.1.1
  -- The call keeps the bytes of the entry's stack from the frame's base up.
  have hkeep4 : ∀ p, scratchRet m S p → G.toNat ≤ p.toNat → (st3.data.dmem.get? p).isSome →
      st4.data.dmem.get? p = st3.data.dmem.get? p := fun p hp hGp hs ↦
    hpost.2.2.2.1 p fun h ↦ by
      rcases h with h | h | h | h
      · exact (hoff p hp).1 h
      · rw [scratch_iff (by rw [hrsp3]; omega), hrsp3] at h
        omega
      · exact h
      · exact not_isNone_of_isSome hs h
  have hmapS : ∀ p, scratchRet m S p → p.toNat < (rspOf m).toNat → (m.dmem.get? p).isSome := by
    intro p hp hlt
    rw [scratchRet_iff (by omega) htop] at hp
    have := stk_mapped hst (a := p) (n := 1) (by omega) (by omega) 0 (by omega)
    rwa [BitVec.add_zero] at this
  refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf4, σ', ?_, hkl⟩
  · rw [hpc4, Nat.add_assoc, b0_next]
  · rw [hrsp4, hrsp3, hGdef]
    exact BitVec.sub_add_cancel _ _
  · rw [NativeRustcX64.reg, hsv4 .rbx rfl, ← NativeRustcX64.reg, hreg3 _ _ hrbx0]
    show env0.load 2 0 8 = E.view
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m.dmem (E.env + BitVec.ofNat 64 0) 8) = E.view
    rw [BitVec.add_zero, hview.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [NativeRustcX64.reg, hsv4 .r15 rfl, ← NativeRustcX64.reg, hreg3 _ _ hr150]
    show E.env + BitVec.ofInt 64 0 = E.env
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  · rw [NativeRustcX64.reg, hsv4 .r14 rfl, ← NativeRustcX64.reg, hreg3 _ _ hr140]
    rfl
  · rw [NativeRustcX64.reg, hsv4 .r12 rfl, ← NativeRustcX64.reg, hreg3 _ _ hr120]
    rfl
  · rw [hrax, hrdi3, ((htls8.of_agree fun i hi ↦ hs13 _ fun h ↦ (hJ _ (hscr _ h)).2 ?_)).2]
    · exact BitVec.add_zero _
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)
  · rw [NativeRustcX64.reg, hsv4 .rbp rfl, ← NativeRustcX64.reg, hreg3 _ _ hrbp0]
    show rspOf m - 48#64 + BitVec.ofInt 64 40 = _
    rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from hz 40]
    bv_omega
  · rw [NativeRustcX64.reg, hsv4 .r13 rfl, ← NativeRustcX64.reg,
      hreg3 _ _ (hkeep0 .r13 (mem_allRegs _) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))]
    rfl
  · -- The pushes, written by `b0` and kept by the call.
    have hw : ∀ (o : Nat) (x : Reg64), o + 8 ≤ 48 →
        (∀ j < 8, findWrite 0 (o + j) q0.out.mem = some (.reg x, j)) →
        WordAt st3.data.dmem (rspOf m - 48#64 + BitVec.ofNat 64 o) 8 (reg m x).toNat := fun o x ho hf ↦
      ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt (hm3.bytesAt_write (r := 0) rfl ho hf)
    have ha : ∀ o : Nat, o ≤ 48 → rspOf m - 48#64 + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 (48 - o) :=
      fun o ho ↦ by bv_omega
    have hsv3 : Saves m st3.data.dmem := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := hw 40 .rbp (by omega) (by rw [hmem0]; decide)
        rwa [ha 40 (by omega)] at this
      · have := hw 32 .r15 (by omega) (by rw [hmem0]; decide)
        rwa [ha 32 (by omega)] at this
      · have := hw 24 .r14 (by omega) (by rw [hmem0]; decide)
        rwa [ha 24 (by omega)] at this
      · have := hw 16 .r13 (by omega) (by rw [hmem0]; decide)
        rwa [ha 16 (by omega)] at this
      · have := hw 8 .r12 (by omega) (by rw [hmem0]; decide)
        rwa [ha 8 (by omega)] at this
      · have := hw 0 .rbx (by omega) (by rw [hmem0]; decide)
        rwa [BitVec.add_zero] at this
    refine hsv3.of_same (by omega) fun p hp ↦ ?_
    have hp' := hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hr48] at hp'
    have hs : scratchRet m S p := hscr _ (hpushIn _ hp)
    exact hkeep4 p hs (by omega) (hk13 _ (hmapS p hs (by omega)))
  · have hf1 := Frame.of_writes hpre hk13 hs13 hscr
    refine (hf1.trans (Frame.of_post hpost)).mono (fun p hp ↦ ?_)
      fun p hp ↦ by rcases hp with h | h <;> exact h
    rw [scratch_iff (by omega)]
    rcases hp with h | h
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
      omega
    · rw [scratch_iff (by rw [hrsp3]; omega), hrsp3] at h
      omega

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
