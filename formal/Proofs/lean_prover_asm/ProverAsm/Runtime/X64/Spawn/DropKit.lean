module

public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# Drop functions: tail calls, `free`, and a range of a block as a callee's

A drop function of the standard library ends in a jump to the next one, often to `free`. This module adds to `Kit.lean`:

- `Saves`: the words that a function keeps in its frame, through a walk (`Fn.saves_walk`) and a call (`Fn.saves_call`);
- `Fn.tailOk`, `Fn.tail_ret`, `Fn.tail_back`: a tail call, entered with the function's own RSP and return address;
- `free_apply`: `free` of a block that the function holds, as an effect;
- `Fn.blk_out`, `Fn.ws_out`: a part of a held block, or of a range that the function may write, as a callee's out bytes.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open NativeRustcX64.Sym (addr_add)
open ProverX64V3Clmul.KeccakGkr (scratch_iff)

@[expose] public section

/-- **The words `sv` in the frame**: each an offset and its value. -/
def Saves (F : Nat) (m0 : MachineData) (sv : List (Nat × BitVec 64)) (m : MachineData) : Prop :=
  ∀ q ∈ sv, WordAt m.dmem (frm F m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- The words are in the frame or the return address, from `lo` on. -/
def savesIn (F lo : Nat) (sv : List (Nat × BitVec 64)) : Prop := ∀ q ∈ sv, lo ≤ q.1 ∧ q.1 + 8 ≤ F + 8

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S F S' : Nat} {σ0 σ σ' : RtState} {take ws rs wins L L' R tk gv : List Blk}
  {m0 m m1 d d' : MachineData} {vars : Nat → BitVec 64} {ret a p : BitVec 64} {o n N lo : Nat} {G : BitVec 64 → Prop}
  {lim : List (Nat × Nat × Nat)} {sv : List (Nat × BitVec 64)}

/-- **The kept words through a walk** that writes the frame below them. -/
theorem Fn.saves_walk (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) (hw : Wins L wins)
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim)
    (hs : SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim)) (ho : limLow lo lim = true)
    (hi : savesIn F lo sv) (hv : Saves F m0 sv m) : Saves F m0 sv m1 := fun q hq ↦ by
  obtain ⟨h1, h2⟩ := hi q hq
  refine h.keep hB hw hl hs (List.all_eq_true.mpr fun x hx ↦ ?_) h2 (hv q hq)
  have := List.all_eq_true.mp ho x hx
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.ble_eq] at this ⊢
  omega

/-- **The kept words through a call** that writes nothing of the stack for its caller. -/
theorem Fn.saves_call (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (e : Eff rt S' σ σ' G tk gv m1 m) (hr : rspOf m1 = frm F m0) (hS : F + S' ≤ S) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → ¬ scratchRet m0 S p) (hi : savesIn F lo sv) (hv : Saves F m0 sv m1) : Saves F m0 sv m :=
  fun q hq ↦ by
    obtain ⟨-, h2⟩ := hi q hq
    exact h.call_frm hB e hr hS hL h2 (fun i hi' hg ↦ hG _ hg (h.frm_scr (by omega))) (hv q hq)

/-! ## A tail call -/

/-- **A tail callee's entry**, at the function's own RSP. -/
theorem Fn.tailOk (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L d)
    (hr : rspOf d = rspOf m0) (hS : S' ≤ S) (hd : d.df = false) (hL : L.Perm (tk ++ L')) : CallOk rt S' σ tk d :=
  hB.callOk h.ok (j := 0) (hr.trans (BitVec.sub_zero _).symm) (by omega) rfl hd hL

omit [Kraken.Labels] in
/-- **It returns to the function's caller**: the return address is as it was. -/
theorem tail_ret (hr : rspOf d = rspOf m0) (hw : WordAt d.dmem (rspOf m0) 8 (retOf m0).toBitVec.toNat) :
    retOf d = retOf m0 := by
  have h1 : WordAt d.dmem (rspOf d) 8 (retOf d).toBitVec.toNat := wordAt_ret (by rw [hr]; exact hw.1)
  rw [hr] at h1
  have h2 := BitVec.eq_of_toNat_eq (h1.2.symm.trans hw.2)
  rw [← Int64.ofBitVec_toBitVec (retOf d), h2, Int64.ofBitVec_toBitVec]

/-- **The body after a tail call** that writes `G`. -/
theorem Fn.tail_back (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L d)
    (e : Eff rt S' σ σ' G tk gv d d') (hr : rspOf d = rspOf m0) (hS : S' ≤ S) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → Wr S ws m0 p ∨ InBlks L p) : Body rt σ0 take (Wr S ws m0) R m0 σ' (gv ++ L') d' :=
  hB.call e hL fun p hp ↦ hp.elim (hG p) fun hp ↦ .inl (.inl (by
    have h1 := h.pre.1.1
    rw [scratch_iff (by rw [hr]; omega), hr] at hp
    rw [scratch_iff h1]
    omega))

/-! ## Parts of blocks and ranges -/

omit [Kraken.Labels] in
theorem part_in (hn : NoWrap a N) (ho : o + n ≤ N) {i : Nat} (hi : i < n) :
    InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [addr_add]
  exact Hrk.inRange_at hn (by omega)

omit [Kraken.Labels] in
theorem part_nw (hn : NoWrap a N) (ho : o + n ≤ N) : NoWrap (a + BitVec.ofNat 64 o) n := by
  unfold NoWrap at hn ⊢
  have e : (a + BitVec.ofNat 64 o).toNat ≤ a.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
  omega

omit [Kraken.Labels] in
/-- A part of the caller's bytes. -/
theorem callerBytes_part (h : CallerBytes σ S m a N) (ho : o + n ≤ N) : CallerBytes σ S m (a + BitVec.ofNat 64 o) n := by
  refine ⟨fun i hi ↦ ?_, part_nw h.2.1 ho, fun i hi ↦ ?_⟩
  · rw [addr_add]; exact h.1 _ (by omega)
  · rw [addr_add]; exact h.2.2 _ (by omega)

/-- A part of out bytes. -/
theorem outOk_part (h : OutOk σ S m a N) (ho : o + n ≤ N) : OutOk σ S m (a + BitVec.ofNat 64 o) n :=
  ⟨callerBytes_part h.1 ho, fun l hl i hi hq ↦ by
    obtain ⟨j, hj, he⟩ := inRange_off hq
    exact h.2 l hl i hi (he ▸ part_in h.1.2.1 ho hj)⟩

/-- **A held block** at a callee's entry. -/
theorem Fn.blk_out (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m)
    (hr : rspOf m = frm F m0) (hS : F + S' ≤ S) (hb : (a, N) ∈ L) : OutOk σ S' m a N :=
  ⟨hB.blk h.pre h.take_off hr hS hb, fun l hl i hi hq ↦ hB.at_.2.2.2.1 _ (hB.mem_live hb) l hl i hi hq⟩

/-- **A range that the function may write**, at a callee's entry. -/
theorem Fn.ws_out (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m)
    (hr : rspOf m = frm F m0) (hS : F + S' ≤ S) (hb : (a, N) ∈ ws) : OutOk σ S' m a N :=
  have h1 := h.ws _ hb
  ⟨hB.callerBytes h.pre hr hS h1.1.1 h1.2.2, h1.1.2⟩

/-- The same at a tail callee's entry. -/
theorem Fn.ws_tail (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m)
    (hr : rspOf m = rspOf m0) (hS : S' ≤ S) (hb : (a, N) ∈ ws) : OutOk σ S' m a N :=
  have h1 := h.ws _ hb
  ⟨hB.callerBytes h.pre (j := 0) (hr.trans (BitVec.sub_zero _).symm) (by omega) h1.1.1 h1.2.2, h1.1.2⟩

end

/-- **`free` of a block that the function holds.** -/
theorem free_apply [Host] {rt : Runtime} {S : Nat} {σ : RtState} {p : BitVec 64} {n : Nat} {st : MachineState} (hf : FreeSpec rt S)
    (hpc : st.pc = Kraken.label! "free") (hok : CallOk rt S σ [(p, n)] st.data) (hdi : reg st.data .rdi = p) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      ∃ σ', Eff rt S σ σ' NoG [(p, n)] [] st.data st'.data) st := by
  obtain ⟨⟨h1, h2, h16⟩, ⟨R, hR⟩, h3⟩ := hok
  have hl : (p, n) ∈ σ.live := hR.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _))
  obtain ⟨h4, h5, h6, -⟩ := h1.2.2.1.2.2 _ hl
  refine (Spec.apply (hf σ n) hpc ⟨⟨h1, .inr ?_⟩, (by call_rule h2)⟩).mono fun st' ⟨g1, g2, g3, g4⟩ ↦ ⟨g1, g2, ?_⟩
  · rw [hdi]
    exact ⟨hl, h4, h5, fun i hi ↦ h3 _ ⟨_, List.mem_singleton_self _, Hrk.inRange_at h5 hi⟩⟩
  · have h7 := Eff.of_free g3 (by rw [hdi]; exact h6) g4
    rwa [hdi] at h7

end

end ProverAsm.Runtime.Spawn
