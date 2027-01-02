module

public import ProverX64V3Clmul.Whir.RecDrain.Contract
public import ProverX64V3Clmul.Whir.Slots.Kit
public meta import ProverAsm.Whir.X64.RecDrain.Call
import ProverAsm.Runtime.RunKept
import all ProverAsm.Whir.X64.RecDrain.Call

/-!
# The recursive prover's out-of-domain value: every claim beside others

- `σE`: the runtime's state that owns nothing: a claim beside others knows no state of the runtime, and the walks need one only as a name.
- `sCall`: from the entry to the call of `__tls_get_addr`. `atPost`: back from it, at the walks' cut `post`, whose entry is the claim's with the memory after the call.
- `rec_run`: **the job meets its contract `ClaimRunSlots`.**
-/

namespace ProverX64V3Clmul.Whir.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Whir
open ProverAsm.Whir.X64.RecDrain ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

/-- The runtime's state that owns nothing. -/
def σE : RtState := { own := fun _ ↦ False, live := [], tls := fun _ ↦ 0, thr := fun _ ↦ 0, arg := fun _ ↦ 0 }

/-- **At the call of `__tls_get_addr`**: the registers and the frame's words that the code reads after it, and the memory. -/
structure AtC [Host] (k S : Nat) (P : Prm) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 14)
  rsp : rspOf st.data = rspOf m - BitVec.ofNat 64 112
  rdi : reg st.data .rdi = tlsA
  df : st.data.df = false
  r12 : st.data.regs.get64 .r12 = P.v
  r14 : st.data.regs.get64 .r14 = reg m .rsi
  r15 : st.data.regs.get64 .r15 = P.data
  rbx : st.data.regs.get64 .rbx = reg m .rdx
  words : ∀ w ∈ pushW.tail, ∀ i < 8, ∃ r : Reg64, w.v = .var r.idx ∧ st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (reg m r) i)
  mem : ∀ q, (m.dmem.get? q).isSome → ¬ scratch m S q → st.data.dmem.get? q = m.dmem.get? q

end

public section

variable [Host] {k S : Nat} {rt : Runtime} {P : Prm} {c : Claim} {m : MachineData} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **To the call.** -/
theorem sCall (rt : Runtime) (hp : Placed code k) (hr : Runs tr S m P c) (h : Pre S P c σE m) (hS : 112 ≤ S) : Eventually tr (AtC k S P m) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.bindR (entry_step (rt := rt) hp hr h hS) fun st ⟨g, hA⟩ ↦ ?_
  obtain ⟨hdf, -, hb⟩ := hA.p
  have hc : Std0 pre = true := by decide +kernel
  have h17 := base17 hA
  have h5 : g 5 = P.data := (hA.fixed.regs .rdi).trans h.rdi
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have h112 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m) (n := 112) (by omega)
  refine At2.walkR (fun s P h ↦ .single (hr s P h)) hp hA (cut_in h hS hA hc hb (by decide +kernel) rfl) (cuts := cuts) (jt := jumpTable code) wPre ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have r0 : (pre.envAt k g st.data).regions[0]? = some (rspOf m - BitVec.ofNat 64 112, 120) := region_get h hA hc hb (d := st.data) (i := 0) (by decide)
  have r1 : (pre.envAt k g st.data).regions[1]? = some (P.data, 16) := region_get h hA hc hb (d := st.data) (i := 1) (by decide)
  have r3 : (pre.envAt k g st.data).regions[3]? = some (P.v, 24) := region_get h hA hc hb (d := st.data) (i := 3) (by decide)
  have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 112 := by
    refine (hm.regs .rsp (.ptr 0 0) rfl).trans ?_
    show (pre.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq r0]; exact BitVec.add_zero _
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel)
  have hlim : ∀ {a : BitVec 64}, InLim (pre.envAt k g st.data) [(0, 0, 8)] a → (rspOf m).toNat - 112 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 104 := fun {a} ha ↦ by
    obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := ha
    rw [List.mem_singleton] at hq
    subst hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r0.symm.trans hbq))
    rw [h112] at h1 h2
    simp only at h1 h2
    omega
  -- a byte of the frame above the call's own slot
  have fr : ∀ i, 8 ≤ i → i < 120 → (rspOf m - BitVec.ofNat 64 112 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 112 + i := fun i _ hi ↦ by
    rw [toNat_add_ofNat _ _ (by rw [h112]; omega), h112]
  have hword : ∀ w ∈ pushW, ∀ i < 8, st1.data.dmem.get? (rspOf m - BitVec.ofNat 64 112 + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (pre.envAt k g st.data)) i) :=
      fun w hw i hi ↦ by
    have hw' : w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ w.off + 8 ≤ 120 := (by decide : ∀ w ∈ pushW, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ w.off + 8 ≤ 120) w hw
    have h1 := hA.m.known w (List.mem_append_left _ hw) i (by omega)
    rw [hw'.1, Env.base_eq r0] at h1
    rw [← h1]
    refine hso _ fun hl ↦ ?_
    have := hlim hl
    rw [fr _ (by omega) (by omega)] at this
    omega
  refine .done _ ⟨hpc.1, hpc.2, hrsp, hm.regs .rdi (.label tlsIdxLabel) rfl, hm.df.trans hdf, ?_, ?_, ?_, ?_, fun w hw i hi ↦ ?_, fun q hq hn ↦ ?_⟩
  · refine (hm.regs .r12 (.ptr 3 0) rfl).trans ?_
    show (pre.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq r3]; exact BitVec.add_zero _
  · exact (hm.regs .r14 (.var 4) rfl).trans (hA.fixed.regs .rsi)
  · refine (hm.regs .r15 (.ptr 1 0) rfl).trans ?_
    show (pre.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq r1]; exact BitVec.add_zero _
  · exact (hm.regs .rbx (.var 3) rfl).trans (hA.fixed.regs .rdx)
  · obtain ⟨r, hr⟩ : ∃ r : Reg64, w.v = .var r.idx := by
      simp only [pushW, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.rbp, rfl⟩
      · exact ⟨.r15, rfl⟩
      · exact ⟨.r14, rfl⟩
      · exact ⟨.r13, rfl⟩
      · exact ⟨.r12, rfl⟩
      · exact ⟨.rbx, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [hrsp, hword w (List.mem_of_mem_tail hw) i hi, hr]
    exact congrArg (fun v ↦ some (Sym.byteOf v i)) (hA.fixed.regs r)
  · by_cases hs : scratchRet m S q
    · -- the return address
      have hs := (KeccakGkr.scratchRet_iff hS0 hS1).1 hs
      have hn : ¬ _ := fun h' ↦ hn ((KeccakGkr.scratch_iff hS0).2 h')
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m) (n := 8) (a := q) (by omega) (by omega)
      have h1 := hword ⟨0, 112, 8, .var 16⟩ (by simp [pushW]) i hi
      rw [show rspOf m - BitVec.ofNat 64 112 + BitVec.ofNat 64 (112 + i) = rspOf m + BitVec.ofNat 64 i by rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at h1
      rw [h1, show (Sym.var 16).eval (pre.envAt k g st.data) = word m.dmem (rspOf m) from hA.fixed.ret]
      refine (get?_of_word (fun j hj ↦ ?_) hi).symm
      have := h.stk.2.2 (S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · refine (hso q fun hl ↦ hs ?_).trans (mine_kept_f h hS hA hc hb (by decide +kernel) ⟨hq, id, hs⟩)
      have := hlim hl
      exact (KeccakGkr.scratchRet_iff hS0 hS1).2 (by omega)

/-- The ghosts back from the call: `27` RAX. -/
@[expose] def gB (m : MachineData) (P : Prm) (c : Claim) (tb : BitVec 64) (j : Nat) : BitVec 64 := if j = 20 then P.v else if j = 27 then tb else gE m P c j

/-- **Back from the call**, at the cut `post`; the claim's entry has the memory after the call. -/
theorem atPost {d : DataMem} {st1 st : MachineState} {tb : BitVec 64} (h : Pre S P c σE { m with dmem := d }) (hS : 112 ≤ S) (hC : AtC k S P m st1) (hb : Back 112 tb st1 d st)
    (hcell : P.cell = tb + dtpA) :
    At2 k { m with dmem := d } 112 (Out σE S { m with dmem := d }) noH post (PC rt σE { m with dmem := d } P c) (gB { m with dmem := d } P c tb) st (rtRel σE.own) := by
  have hE := entry_at (k := k) h hS
  have lo : ∀ j < 20, gB { m with dmem := d } P c tb j = g0 { m with dmem := d } j := fun j hj ↦ by
    unfold gB gE
    repeat rw [ite_eq_right (by omega)]
  have hf : Fixed { m with dmem := d } 112 (gB { m with dmem := d } P c tb) :=
    ⟨fun r ↦ (lo _ (by cases r <;> decide)).trans (hE.fixed.regs r), (lo 16 (by decide)).trans hE.fixed.ret, by rw [lo 17 (by decide)]; exact hE.fixed.base⟩
  have e17 : gB { m with dmem := d } P c tb 17 = rspOf m - BitVec.ofNat 64 112 := (lo 17 (by decide)).trans g0_17
  have e5 : gB { m with dmem := d } P c tb 5 = P.data := (hf.regs .rdi).trans h.rdi
  have e18 : gB { m with dmem := d } P c tb 18 = tabA := (lo 18 (by decide)).trans g0_18
  have hB : Bases P c (gB { m with dmem := d } P c tb) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hc : Std0 post = true := by decide +kernel
  have hmem := hb.mem
  have reg0 : ∀ {r : Nat}, r < 10 → (post.regions (gB { m with dmem := d } P c tb))[r]? = (regs0 { m with dmem := d } P c)[r]? := fun hi ↦ regions_eq hc e17 e5 e18 hB hi
  have lt10 : ∀ {r : Nat} {x : BitVec 64 × Nat}, (post.regions (gB { m with dmem := d } P c tb))[r]? = some x → r < 10 := fun hr ↦ by
    have := regions_lt (B := post.toCut) hr; simpa [post, rs0] using this
  have bs : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, i < 10 → (regs0 { m with dmem := d } P c)[i]? = some (b, n) → (post.envAt k (gB { m with dmem := d } P c tb) st.data).base i = b :=
    fun {i b n} hi hr ↦ Env.base_eq (n := n) ((reg0 hi).trans hr)
  have b0 := bs (i := 0) (by decide) rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have h112 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf { m with dmem := d }) (n := 112) (by omega)
  have fr : ∀ i < 120, (rspOf { m with dmem := d } - BitVec.ofNat 64 112 + BitVec.ofNat 64 i).toNat = (rspOf { m with dmem := d }).toNat - 112 + i := fun i hi ↦ by
    rw [toNat_add_ofNat _ _ (by rw [h112]; omega), h112]
  have hkr : KeptR σE S { m with dmem := d } P c st.data.dmem := fun a _ _ ↦ by rw [hmem]
  have sv : ∀ {r : Reg64} {v : BitVec 64}, calleeSaved r = true → st1.data.regs.get64 r = v → st.data.regs.get64 r = v := fun hc hr ↦ (hb.regs _ hc).trans hr
  obtain ⟨htb, -⟩ := inv_tab h.inv
  refine ⟨hb.pc.trans hC.ret, hf, ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩, Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (post_al h hS e17 e5 e18 hB hkr rfl hcell) (fun p hp ↦ by cases hp) (post_bd h e17 e5 e18 hB), by rw [hmem]; exact Kept.toRel (Kept.refl _), by rw [hmem]; exact SameOutside.refl _ _,
    fun r b n hr _ i hi ↦ ?_, fun r hr ↦ (by cases hr), ⟨hb.df, ⟨σE, fun h0 ↦ ⟨?_, ?_⟩, rfl⟩, hB⟩⟩
  · rw [show (post.envAt k (gB { m with dmem := d } P c tb) st.data).regions[r]? = _ from reg0 (lt10 hr)] at hr
    rcases regs0_cases h (by exact (List.getElem?_eq_some_iff.mp hr).1) hr with ⟨-, rfl, rfl⟩ | ⟨-, h1, -⟩
    · rw [h112]; omega
    · exact h1
  · rw [show (post.envAt k (gB { m with dmem := d } P c tb) st.data).regions[r]? = _ from reg0 (lt10 hr)] at hr
    show (st.data.dmem.get? _).isSome
    rw [hmem]
    rcases regs0_cases h (by exact (List.getElem?_eq_some_iff.mp hr).1) hr with ⟨-, rfl, rfl⟩ | ⟨-, -, h1⟩
    · have := fr i hi
      exact (frame_ok h hS (by omega) (by omega)).1
    · exact (h1 i hi).1
  · have l1 := lt10 hr; have l2 := lt10 hr'
    rw [show (post.envAt k (gB { m with dmem := d } P c tb) st.data).regions[r]? = _ from reg0 l1] at hr
    rw [show (post.envAt k (gB { m with dmem := d } P c tb) st.data).regions[r']? = _ from reg0 l2] at hr'
    exact regs0_apart h hS l1 l2 hne (.inl hro) hr hr'
  · have hp : p ∈ [(.rsp, .ptr 0 8), (.rax, .var 27), (.r12, .ptr 3 0), (.r14, .var 4), (.r15, .ptr 1 0), (Reg64.rbx, (Sym.var 3))] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf st.data = (post.envAt k (gB { m with dmem := d } P c tb) st.data).base 0 + BitVec.ofInt 64 8
      rw [b0, hb.rsp, hC.rsp]; rfl
    · exact hb.rax
    · show st.data.regs.get64 .r12 = (post.envAt k (gB { m with dmem := d } P c tb) st.data).base 3 + BitVec.ofInt 64 0
      rw [bs (i := 3) (by decide) rfl, sv rfl hC.r12]; exact (BitVec.add_zero _).symm
    · exact (sv rfl hC.r14).trans (hf.regs .rsi).symm
    · show st.data.regs.get64 .r15 = (post.envAt k (gB { m with dmem := d } P c tb) st.data).base 1 + BitVec.ofInt 64 0
      rw [bs (i := 1) (by decide) rfl, sv rfl hC.r15]; exact (BitVec.add_zero _).symm
    · exact (sv rfl hC.rbx).trans (hf.regs .rdx).symm
  · show st.data.dmem.get? ((post.envAt k (gB { m with dmem := d } P c tb) st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (post.envAt k (gB { m with dmem := d } P c tb) st.data)) i)
    rw [hmem]
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp (show w ∈ ⟨0, 112, 8, .var 16⟩ :: pushW.tail from hw) with rfl | hw
      · show d.get? ((post.envAt k (gB { m with dmem := d } P c tb) st.data).base 0 + BitVec.ofNat 64 (112 + i)) = some (Sym.byteOf (gB { m with dmem := d } P c tb 16) i)
        rw [b0, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel, hf.ret]
        refine get?_of_word (fun j hj ↦ ?_) hi
        have := h.stk.2.2 (S + j) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
      · have hw8 : w.r = 0 ∧ w.n = 8 ∧ w.off + 8 ≤ 120 := (by decide : ∀ w ∈ pushW.tail, w.r = 0 ∧ w.n = 8 ∧ w.off + 8 ≤ 120) w hw
        obtain ⟨r, hv, hg⟩ := hC.words w hw i (hw8.2.1 ▸ hi)
        have hi8 : i < 8 := hw8.2.1 ▸ hi
        rw [hw8.1, hv, b0]
        show d.get? (rspOf m - BitVec.ofNat 64 112 + _) = some (Sym.byteOf (gB { m with dmem := d } P c tb r.idx) i)
        rw [← hC.rsp, hb.frame _ (by omega), hg, hf.regs r]
    · have b2 := bs (i := 2) (by decide) rfl
      simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simp only at hi ⊢
        rw [b2, Nat.zero_add]
        exact (htb i (by simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega)).trans (congrArg some (tab0_byte i hi))
      · simp only at hi ⊢
        rw [b2]
        exact (htb (8 + i) (by simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega)).trans (congrArg some (tab1_byte i hi))
  · obtain rfl : p = (tabLabel, 2) := List.mem_singleton.mp hp
    exact bs (i := 2) (by decide) rfl
  · have l1 := lt10 hr
    rw [reg0 l1] at hr
    rcases regs0_cases h l1 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, h1⟩
    · have := fr i hi
      exact (frame_ok h hS (by omega) (by omega)).2.2
    · exact (h1 i hi).not_out h
  · rw [ProverAsm.Bus.X64.RtAt, hmem]
    exact ⟨h0.1, ⟨h0.2.1, h0.2.2, rfl, rfl⟩, fun a h ↦ h.elim⟩
  · exact HoleKept.of_sameOutside (R := fun _ ↦ False) (by rw [hmem]; exact SameOutside.refl _ _) fun _ h ↦ h.elim

/-- **From there to the return**: the slot is written, and the rest of data memory stays but on the stack. -/
theorem leave (rt : Runtime) (hp : Placed code k) (hr : Runs tr S m P c) (h : Pre S P c σE m) (hS : 112 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 112 (Out σE S m) noH post (PC rt σE m P c) g st (rtRel σE.own)) :
    Eventually tr (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = false ∧
      ∀ q, (m.dmem.get? q).isSome → ¬ scratch m S q → st'.data.dmem.get? q = (recDrainEff P.base P.p P.eq c m.dmem).get? q) st := by
  refine Eventually.bindR (post_step hp hr h hS hA) fun st1 ⟨g1, h1⟩ ↦ ?_
  refine Eventually.bindR (loops_end hp hr h hS h1) fun st2 ⟨g2, h2⟩ ↦ ?_
  refine Eventually.monoR (ex_step hp hr h hS h2) fun st' ⟨a1, a2, a3, a4, _, _, a5⟩ ↦ ⟨a1, a2, ?_, a4, fun q hq hn ↦ a5 q ?_⟩
  · rcases rtRel_cases with h | h <;> rw [h] at a3 <;> exact a3.1
  rintro (hs | hs | hs)
  · exact hn hs
  · exact hs
  · unfold Unm at hs
    rw [Option.isNone_iff_eq_none.mp hs] at hq; cases hq

omit [Host] in
theorem slotSum_some (p eq : List E) (o : Option E) {s t : Nat} (h : s < t) : ∃ x, slotSum p eq o s t = some x := by
  unfold slotSum
  obtain ⟨n, hn⟩ : ∃ n, t - s = n + 1 := ⟨t - s - 1, by omega⟩
  rw [hn, List.range'_concat, List.foldl_append]
  exact ⟨_, rfl⟩

variable {e : DataMem} {B : BitVec 64 → Prop} {tb : BitVec 64}

/-- **What a claim finds, in the walks' terms.** -/
theorem pre_of (hi : RecIn P e) (hpl : RecPlaces P B) (h : Entry (tasksOf P) S P.T P.tasks B e P.data tb c m) : Pre S (atCell P (tb + dtpA)) c σE m := by
  have hw := h.claim.2.2
  have hT : 0 < slotBytes * P.T := Nat.mul_pos (by decide) (by omega)
  have hap : Apart (tb + dtpA) 8 P.base (slotBytes * P.T) := KeccakGkr.StepSums.apart_of (by decide) hT fun i hi' j hj he ↦ by
    have f := hi.few
    exact h.num.job (tb + dtpA + BitVec.ofNat 64 i) (inRange_self (by decide) hi') (he ▸ (hpl.slots _ (inRange_self (by omega) hj)).1)
  have hI := hi.inv _ h.num.noWrap hap
  obtain ⟨ks, hk⟩ := h.slot
  have hs32 : ∀ i < 32, InRange (P.slot c.worker) 32 (P.slot c.worker + BitVec.ofNat 64 i) := fun i hi ↦ inRange_self (by decide) hi
  refine ⟨h.rdi, h.rsi, h.rdx, h.stack, fun q hq hJ ↦ ?_, h.num.word, inv_move hI (fun q hq ↦ h.reads q (.inl hq)) fun _ ↦ ⟨⟨_, hk⟩, fun i hi ↦ h.mapped _ (.inr (.inl (hs32 i hi)))⟩,
    CallRule.of h.align h.df, fun _ _ h ↦ h, h.claim.1, h.claim.2.1, hw, fun q hq ↦ hq.elim (fun hq ↦ (hpl.slots q hq).2) fun hq ↦ (h.off q hq).2⟩
  have hB := (h.off q hq).1
  rcases hJ with ⟨r, hr, hJ⟩ | hJ | hJ | hJ | hJ | hJ
  · have hr' : r ∈ rdEnv P ∨ r = (tb + dtpA, 8) := by
      simp only [envRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rdEnv]
    rcases hr' with hr' | rfl
    · exact hB (hpl.reads q (.inl ⟨r, hr', hJ⟩))
    · exact h.num.stack q hJ hq
  · exact hB (hpl.reads q (.inr (.inl hJ)))
  · exact hB (hpl.reads q (.inr (.inr (.inl hJ))))
  · exact hB (hpl.slots q hJ).1
  · exact hB (hpl.reads q (.inr (.inr (.inr (.inl hJ)))))
  · exact hB (hpl.reads q (.inr (.inr (.inr (.inr hJ)))))

end

public section

variable [Host] {k S : Nat} {P : Prm} {e : DataMem} {B : BitVec 64 → Prop}

/-- **The job of the out-of-domain value meets its contract**: on `S` bytes of stack, the runtime's budget below the frame of `112`, every claim returns, writes its worker's slot only, and
adds its chunks' sums to it. It does not stop: `Stp` is any set. -/
theorem rec_run {rt : Runtime} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {Stp : MachineState → Prop} (hp : Placed code k) (hd : job.data = P.data)
    (hen : job.entry = Host.addrOf k) (hn : job.tasks = P.tasks) (hS : rt.budget + 112 ≤ S) (hi : RecIn P e) (hpl : RecPlaces P B) :
    ClaimRunSlots rt S P.T tbs True job cell B (slotsOf P) (fun _ ↦ rdB P) (tasksOf P).W (tasksOf P).Q (fun _ ↦ 1) Stp e := by
  have hok : (tasksOf P).Ok P.T job.tasks B e := hn ▸ ok hi hpl
  have hl : ∀ (c : Claim) (m m' : MachineData), rspOf m' = rspOf m →
      Runs (RunStepIn Host.exe rt.loose (Rd (tasksOf P) S (tbs c.worker) c m) (Wr (tasksOf P) S c m)) S m' (atCell P (tbs c.worker + dtpA)) c := fun c m m' hr s Q hs ↦
    .inl (step1Acc_iff.mp (hs.mono (fun q hq ↦ by
      have sr : scratchRet m' S q → scratchRet m S q := fun h ↦ by unfold scratchRet at *; rwa [hr] at h
      rcases hq with ⟨r, hr, hq⟩ | hq | hq | hq | hq | hq
      · simp only [envRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
        have R : ∀ {r : BitVec 64 × Nat}, r ∈ rdEnv P → InRange r.1 r.2 q → Rd (tasksOf P) S (tbs c.worker) c m q := fun h1 h2 ↦ .inl (.inl ⟨_, h1, h2⟩)
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact R (by simp [rdEnv]) hq
        · exact R (by simp [rdEnv]) hq
        · exact R (by simp [rdEnv]) hq
        · exact R (by simp [rdEnv]) hq
        · exact R (by simp [rdEnv]) hq
        · exact R (by simp [rdEnv]) hq
        · exact .inr (.inr (.inr (.inl hq)))
      · exact .inl (.inr (.inr (.inl hq)))
      · exact .inr (.inl (.inl hq))
      · exact .inl (.inr (.inr (.inr (.inl hq))))
      · exact .inl (.inr (.inr (.inr (.inr hq))))
      · exact .inr (.inr (.inl (sr hq)))) fun q hq ↦ hq.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (by unfold scratchRet at *; rwa [hr] at h)))
  have hS' : 112 ≤ S := by omega
  refine SlotTasks.run_of_turns hok (f := 112) (by decide) hS (fun _ m st ↦ AtC k S P m st) (fun c m h ↦ ?_) fun c m d st1 st h hat hC h' hb ↦ ?_
  · rw [hd, hn] at h
    have hpre := pre_of hi hpl h
    rw [hen]
    refine (run_kept (sCall rt hp (hl c m m rfl) hpre hS')).monoR fun st' ⟨hc, hs, hk⟩ ↦ ⟨⟨hc.pc, hc.rsp, hc.rdi, ⟨fun q hq ↦ ?_, hk⟩, hc.df⟩, hc.pc, hc.ret, hc.rsp, hc.rdi, hc.df,
      hc.r12, hc.r14, hc.r15, hc.rbx, hc.words, hc.mem⟩
    by_cases hm : (m.dmem.get? q).isSome
    · exact hc.mem q hm fun h ↦ hq (.inr h)
    · refine hs q fun hw ↦ hm ?_
      rcases hw with hw | hw
      · exact h.mapped q (.inr hw)
      · exact LocalJob.mapped_at h.stack.2.2 hw
  · rw [hd, hn] at h'
    have hpre := pre_of hi hpl h'
    have hr := hl c m { m with dmem := d } rfl
    refine ⟨{ At := fun _ st ↦ st.data.dmem = d ∧ ∃ g, At2 k { m with dmem := d } 112 (Out σE S { m with dmem := d }) noH post (PC rt σE { m with dmem := d } (atCell P (tbs c.worker + dtpA)) c) g st
                (rtRel σE.own)
              turn := fun t st _ _ hA _ ↦ .done _ ⟨hA, .refl _ _ _ _, trivial⟩
              leave := fun st ⟨hmem, g, hA⟩ _ ↦ ?_ },
      .done _ ⟨⟨hb.mem, _, atPost hpre hS' ⟨hC.pc, hC.ret, hC.rsp, hC.rdi, hC.df, hC.r12, hC.r14, hC.r15, hC.rbx, hC.words, hC.mem⟩ hb rfl⟩, by rw [hb.mem]; exact .refl _ _ _ _⟩⟩
    refine (run_kept (leave rt hp hr hpre hS' hA)).monoR fun st' ⟨⟨a1, a2, a3, a4, a5⟩, hs, hk⟩ ↦ ⟨a1, a2, a3, a4, ⟨fun q hq ↦ ?_, hk⟩, fun ks hks ↦ ?_⟩
    · rw [hmem]
      by_cases hm : (d.get? q).isSome
      · refine (a5 q hm fun h ↦ hq (.inr h)).trans ?_
        unfold recDrainEff
        rw [ite_eq_left h'.claim.1]
        refine put_out fun i hi he ↦ hq (.inl ?_)
        rw [optBytes_length] at hi
        rw [← he]; exact inRange_self (by decide) hi
      · refine (hs q fun hw ↦ hm ?_).trans (by rw [hmem])
        rcases hw with hw | hw
        · exact h'.mapped q (.inr hw)
        · exact LocalJob.mapped_at h'.stack.2.2 hw
    · have hks : OptEAt d (P.slot c.worker) (claimsSum P ks) := hks
      obtain ⟨x, hx⟩ := slotSum_some P.p P.eq (claimsSum P ks) h'.claim.1
      show OptEAt st'.data.dmem (P.slot c.worker) (claimsSum P (ks ++ [c]))
      rw [claimsSum, List.foldl_append]
      show OptEAt st'.data.dmem (P.slot c.worker) (slotSum P.p P.eq (claimsSum P ks) c.start c.stop)
      rw [hx]
      refine optE_of_bytes fun i hi ↦ ?_
      have hi' : i < 32 := by rwa [optBytes_length] at hi
      have hq : InRange (P.slot c.worker) 32 (P.slot c.worker + BitVec.ofNat 64 i) := inRange_self (by decide) hi'
      have hB := (hpl.slots _ (slot_sub h'.claim.2.2 hq)).1
      refine (a5 _ (h'.mapped _ (.inr (.inl hq))) fun h ↦ (h'.off _ (BarFix.toRet h)).1 hB).trans ?_
      unfold recDrainEff
      rw [ite_eq_left h'.claim.1]
      show (putBytes d (P.slot c.worker) (optBytes (slotSum P.p P.eq (optOf d (P.slot c.worker)) c.start c.stop))).get? _ = _
      rw [optOf_at hks, hx]
      exact put_in (by rw [optBytes_length]; decide) hi

#guard_axioms rec_run

end

end ProverX64V3Clmul.Whir.RecDrain
