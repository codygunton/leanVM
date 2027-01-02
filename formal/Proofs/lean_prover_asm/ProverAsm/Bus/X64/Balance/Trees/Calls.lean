module

public import ProverAsm.Bus.X64.Balance.Trees.Leaf
public import ProverAsm.Bus.X64.Balance.Runs.TaskCalls
public import ProverAsm.Bus.X64.BalanceCallees.LevelsDrop
public import ProverAsm.Witness.X64.Tramp.Stream
import ProverAsm.Heavy

/-!
# The calls behind the trees (x86-64)

`Body.copy`: `memcpy` from one part of the frame to another. `Body.drop`: the drop of the iterators over the levels' `Vec`s, which are at their ends. `Body.free`: `free` of a held block.
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open

set_option Elab.async false

public section

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {Sr : Nat}

omit [Host] in
private theorem back0 {m m' : MachineData} (h : rspOf m' = rspOf m + 8#64) (h' : rspOf m = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
  rw [h, h']
  generalize rspOf c.m0 = x
  bv_omega

/-- **`free` of the held block `b`.** -/
theorem Body.free (hfree : FreeSpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines own 8 st.data) (hS : Sr + 2464 ≤ c.S) {b : BitVec 64 × Nat} (hm : b ∈ own) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1) (hs : Reaches s0 st)
    (cont : ∀ σ'' st2, st2.pc = retOf st.data → Body c σ'' lines (own.filter (· ≠ b)) 0 st2.data → Stay c [] (psRegion c :: own.filter (· ≠ b)) st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Reaches s0 st2 →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have key : Eventually (step1 Host.exe) (fun st2 ↦ st2.pc = retOf st.data ∧ (∃ σ'', Body c σ'' lines (own.filter (· ≠ b)) 0 st2.data) ∧ Stay c [] (psRegion c :: own.filter (· ≠ b)) st.data st2.data ∧ ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) st :=
    free_step_all (F := 2456) (n := 64) hE.home hE.args hfree hS (by decide) (by decide) hb.call hm hpc hdi fun st2 σ'' h1 h2 h3 h4 h5 h6 _ h8 ↦
      .done _ ⟨h1, ⟨σ'', h2, holeKept_trans hb.hole h8⟩, ⟨h4, ownSame_cons (fun x hx q hq ↦ h6 q (by rw [List.mem_singleton.mp hx] at hq; exact hq)) h5⟩, h3⟩
  exact (eventually_reaches key).bind fun st2 ⟨⟨h1, ⟨σ'', h2⟩, h3, h4⟩, h5⟩ ↦ cont σ'' st2 h1 h2 h3 h4 (hs.trans h5)

/-- **`memcpy` from the frame's bytes at `o2` to those at `o`.** -/
theorem Body.copy {o o2 n : Nat} (hcpy : MemcpySpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines own 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! "memcpy") (hdi : reg st.data .rdi = bf c.m0 o) (hsi : reg st.data .rsi = bf c.m0 o2)
    (hdx : (reg st.data .rdx).toNat = n) (h0 : 0 < n) (ho : o + n ≤ 2408) (ho2 : o2 + n ≤ 2408) (hd : o + n ≤ o2 ∨ o2 + n ≤ o) (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = retOf st.data → Body c σ' lines own 0 st2.data → Stay c [(o, o + n)] (psRegion c :: own) st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      (∀ j v, j + 8 ≤ n → FW c st.data (o2 + j) v → FW c st2.data (o + j) v) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  obtain ⟨f1, d1⟩ := hb.seen_frame (n := Sr) hE hS h0 ho
  obtain ⟨f2, d2⟩ := hb.seen_frame (n := Sr) hE hS h0 ho2
  obtain ⟨f0, -⟩ := hb.seen_frame (n := 0) hE (by omega) h0 ho
  have hrt := hk.rtPre H (by decide) hS
  have hr0 := hk.rtPre (Sr := 0) H (by decide) (by omega)
  have sr : ∀ {q}, scratch st.data Sr q → scratchRet st.data Sr q := fun hq ↦ Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  have hscr : ∀ q, scratch st.data Sr q → scratch c.m0 c.S q := fun q hq ↦ hk.callee_ret H (by omega) hS (sr hq)
  have hstk : ∀ q, scratch st.data Sr q → q.toNat < (rspOf c.m0).toNat - 2464 := fun q hq ↦ ((hk.callee_stk H hS).mp hq).2
  have hap : Apart (bf c.m0 o) n (bf c.m0 o2) n := f1.apart f2 fun q hq hq' ↦ by
    have h1 := bf_range hE (by omega) (by omega) hq
    have h2 := bf_range hE (by omega) (by omega) hq'
    omega
  have hpre : MemcpyPre st.data := by
    show StackOk st.data 0 ∧ Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat ∧ Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat ∧ NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat ∧ NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat ∧
      Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi) (reg st.data .rdx).toNat ∧ Apart (reg st.data .rdi) (reg st.data .rdx).toNat (rspOf st.data) 8
    rw [hdi, hsi, hdx]
    refine ⟨hr0.1, f1.map, f2.map, f1.off.1, f2.off.1, hap, ?_⟩
    have := f0.off.2
    rwa [show rspOf st.data - BitVec.ofNat 64 0 = rspOf st.data from BitVec.sub_zero _] at this
  have hrule : DataRule c.rt (CopyMem Sr st.data) st.data := .of_inv (hk.rule H (by decide) (by omega)) hrt.2.1 fun q hq ↦ hq.elim (fun hq ↦ f1.own q (by rw [hdi, hdx] at hq; exact hq)) fun hq ↦ hrt.2.2.2.1 q hq
  refine lib_step hcpy hpc ⟨hpre, hrt.1, hrule⟩ hs fun st2 p1 p2 p3 p4 p5 ↦ ?_
  obtain ⟨hut, hdf⟩ := p3
  have offD : ∀ q, InRange (bf c.m0 o) n q → ¬ scratch st.data Sr q := fun q hq hx ↦ not_both_of_apart f1.off.2 f1.off.1 (hb.stack_wrap hE hS) hq (sr hx)
  obtain ⟨-, s12, k12, sv12⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hut (by rw [hsi, hdx]; exact f2.map) fun j hj hx ↦ offD _ (by rw [hdi]; exact inRange_lt' (by rw [hdx] at hj; exact hj)) hx
  obtain ⟨⟨dd, ⟨-, hby, -, -⟩, hsc⟩, -⟩ := hut
  rw [hdi, hdx] at s12
  rw [hdi, hsi, hdx] at hby
  have hby2 : BytesAt st2.data.dmem (bf c.m0 o) (bytesOf st.data.dmem (bf c.m0 o2) n) := fun i hi ↦ by
    have hi' : i < n := by simpa [NativeRustcX64.bytesOf] using hi
    exact (hsc _ (offD _ (inRange_lt' hi'))).trans (hby i hi)
  have hb2 : Body c σ' lines own 0 st2.data := by
    refine hb.walk hE (by omega) (back0 p2 hk.rsp) (hdf.trans (hk.rule H (by decide) (by omega)).2.symm) k12 s12 fun q hq ↦ hq.elim (fun hq ↦ (d1 q hq).2.2) fun hq ↦ .inl ⟨hscr q hq, fun hx ↦ ?_⟩
    have h1 := H.rsp
    have h48 : (rspOf c.m0 - 48#64).toNat = (rspOf c.m0).toNat - 48 := H.sub (n := 48) (by omega)
    have := (inRange_iff (show (rspOf c.m0 - 48#64).toNat + 48 ≤ 2 ^ 64 by omega)).mp hx
    have := hstk q hq
    omega
  refine cont st2 p1 hb2 ⟨fun i hi hr ↦ s12 _ fun hx ↦ ?_, fun x hx q hq ↦ s12 q fun hx' ↦ ?_⟩ sv12 (fun j v hj hv ↦ ?_) p5
  · have hn := H.slot_nat hE.args.wrap (F := 2456) (by omega) hi
    rcases hx with hx | hx
    · have := bf_range hE (by omega) (by omega) hx
      have := hr _ (List.mem_singleton_self _)
      simp only at this
      omega
    · have := hstk _ hx
      omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · rcases hx' with hx' | hx'
      · exact (d1 q hx').1 hq
      · exact H.stk_blocks (stk_ret H (hscr q hx')) ⟨_, List.mem_cons_self, hq⟩
    · rcases hx' with hx' | hx'
      · exact (d1 q hx').2.1 ⟨x, hx, hq⟩
      · exact hk.own_stk H hx hq (stk_ret H (hscr q hx'))
  · have hv' : WordAt st.data.dmem (off (bf c.m0 o2) j) 8 v := by rw [bf_off]; exact hv
    have hlt : v < 2 ^ 64 := hv.2 ▸ wordOf_lt_pow _ _ 8
    have := UsizeAt.of_bytesOf hby2 hj (ProverAsm.Bus.X64.usizeAt_of_wordAt hv' hlt)
    rw [bf_off] at this
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt this

/-- **The drop of the levels' iterators** at `272`, which have no element left. -/
theorem Body.drop {k' : Nat} (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Enumerate.code k') (hE : AtEntry c) (hb : Body c σ' lines own 8 st.data) (hS : 2504 ≤ c.S) (hpc : st.pc = Kraken.label! levelsDropLabel) (hdi : reg st.data .rdi = bf c.m0 272)
    (hdone : LevelsDoneAt st.data.dmem (bf c.m0 272)) (hs : Reaches s0 st)
    (cont : ∀ σ'' st2, st2.pc = retOf st.data → Body c σ'' lines own 0 st2.data → Stay c [] (psRegion c :: own) st.data st2.data → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  obtain ⟨f1, d1⟩ := hb.seen_frame (n := 40) hE (by omega) (o := 272) (k := 288) (by decide) (by decide)
  let X : BitVec 64 → Prop := fun p ↦ InHole p ∧ (st.data.dmem.get? p).isNone
  have hn : ∀ p, X p → (st.data.dmem.get? p).isNone := fun _ h ↦ h.2
  have hrun := ProverAsm.Bus.X64.BalanceCallees.LevelsDrop.levelsDrop_ends (rt := c.rt.fence X) (S := 40) hp (Nat.le_refl _) (σ'.guard X) st.data
    ⟨(hk.rtPre H (by decide) (by omega)).fence hn, hk.rule H (by decide) (by omega), by rw [hdi]; exact f1.map, by rw [hdi]; exact hdone, fun r hr ↦ by
      obtain rfl := List.mem_singleton.mp hr
      rw [hdi]
      exact ⟨f1.off, fun i hi ↦ RtState.not_guard hn (f1.map i hi) (f1.own _ (inRange_lt' hi)), f1.got⟩, List.pairwise_singleton _ _⟩
  rw [show (⟨st.data, Kraken.label! levelsDropLabel⟩ : MachineState) = st by rw [← hpc]] at hrun
  refine (eventually_reaches hrun).bind fun st2 ⟨⟨p1, p2, p3, p4⟩, hs2⟩ ↦ ?_
  obtain ⟨σ'', e, hrt, hn'⟩ := RtPostRel.of_fence hn p3
  have elive : σ''.live = σ'.live := (congrArg RtState.live e).symm
  have howned : ∀ q, σ''.own q → σ'.own q ∨ (st.data.dmem.get? q).isNone := fun q hq ↦ by
    have h1 : (σ'.guard X).own q := by rw [e]; exact .inl hq
    exact h1.imp_right (hn q)
  exact cont σ'' st2 p1 (hb.rtCall (old := []) (new := []) hE (Sr := 40) (by omega) hrt (fun p hq hu ↦ hn' p ⟨hq, hu⟩) (back0 p2 hk.rsp) p4 (fun x ↦ by rw [elive]; simp) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun q hq ↦ hq.elim)
    (fun q hq ↦ hq.elim) (fun _ h ↦ h.elim) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun x hx ↦ .inl ⟨hx, List.not_mem_nil⟩) (own_nodup hk)) ⟨frSame_rt H hE.args hk (by omega) hrt fun _ _ hq ↦ hq.elim,
      ownSame_cons (ps_same_rt H hk (by decide) (by omega) hrt fun q _ hx ↦ hx.elim) (ownSame_rt H hk (by decide) (by omega) hrt (fun _ h ↦ h) fun x _ q _ hx' ↦ hx'.elim)⟩ (hs.trans hs2)

end

#guard_axioms Body.free
#guard_axioms Body.copy
#guard_axioms Body.drop

end

end ProverAsm.Bus.X64.Balance.Trees
