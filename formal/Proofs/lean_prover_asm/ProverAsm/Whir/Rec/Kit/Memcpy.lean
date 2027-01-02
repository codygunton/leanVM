module

public import ProverAsm.Whir.Rec.Kit.Plain
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Runtime.Mono
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# A call of `memcpy` into a held block

`memcpy_step`: the block `p` gets `c` bytes of the held block that starts at `q`. The frame, the `ProverState` and the other held blocks stay.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)

public section

variable [Host] {rt : Runtime} {S n : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F c c' : Nat} {p q : BitVec 64} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A call of `memcpy`** from a held block into another one. -/
theorem memcpy_step (hmc : MemcpySpec rt n) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines ((p, c) :: own) st.data) (h16 : (F + 8) % 16 = 0) (hS : 48 ≤ F) (hn : n + (F + 8) ≤ S) (hpc : st.pc = Kraken.label! "memcpy")
    (hr : Reaches s0 st) (hdi : reg st.data .rdi = p) (hsi : reg st.data .rsi = q) (hdx : (reg st.data .rdx).toNat = c) (hq : (q, c') ∈ own) (hc : c ≤ c')
    (cont : ∀ st', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines ((p, c) :: own) st'.data → BytesAt st'.data.dmem p (bytesOf st.data.dmem q c) →
      FrSame m0 F (F + 8 + 8) [] st.data.dmem st'.data.dmem → OwnSame ((ps, proverStateBytes) :: own) st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hm1 : (p, c) ∈ (p, c) :: own := List.mem_cons_self
  have hm2 : (q, c') ∈ (p, c) :: own := List.mem_cons_of_mem _ hq
  have l1 := hk.la.2.2 _ (hk.own.live _ hm1)
  have l2 := hk.la.2.2 _ (hk.own.live _ hm2)
  have hnd := own_nodup hk.own hk.la
  have hpn : (p, c) ∉ own := (List.nodup_cons.mp hnd).1
  have h1 := H.rsp
  have hoff : ∀ b ∈ own, ∀ x, InRange b.1 b.2 x → ¬ InRange p c x := fun b hb x h3 h4 ↦ hpn (live_eq hk.la (hk.own.live _ hm1) (hk.own.live _ (List.mem_cons_of_mem _ hb)) h4 h3 ▸ hb)
  have hW : ∀ x, InRange p c x → Mine S ps ((p, c) :: own) m0 x := fun x hx ↦ .inr (.inr ⟨_, hm1, hx⟩)
  obtain ⟨p1, p2, p3, -⟩ := plain_pre H hk h16 hS hn (W := InRange p c) hW
  have hrs : (rspOf st.data).toNat = (rspOf m0).toNat - (F + 8) := by rw [hk.rsp, H.sub (by omega)]
  have hwq : NoWrap q c := Nat.le_trans (Nat.add_le_add_left hc _) l2.2.1
  refine spec_step hmc hpc ⟨⟨ProverAsm.Runtime.StackOk.down p1 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, p1, ?_⟩ hr fun st' hpc' hsp ⟨⟨⟨d, hQ, hs⟩, hkp⟩, hdf⟩ hr' ↦ ?_
  · rw [hdi, hdx]; exact l1.1
  · rw [hsi, hdx]; exact fun i hi ↦ l2.1 i (Nat.lt_of_lt_of_le hi hc)
  · rw [hdi, hdx]; exact l1.2.1
  · rw [hsi, hdx]; exact hwq
  · rw [hdi, hsi, hdx]
    exact Fragment.apart_of_disjoint l1.2.2.2.2.1 l1.2.2.2.2.1 l1.2.1 hwq fun x hx hx' ↦ hoff _ hq x (Nat.lt_of_lt_of_le (show (x - q).toNat < c from hx') hc) hx
  · rw [hdi, hdx]
    have hw8 : NoWrap (rspOf st.data) 8 := by unfold NoWrap; omega
    refine Fragment.apart_of_disjoint l1.2.2.2.2.1 (by decide) l1.2.1 hw8 fun x hx hx' ↦ hk.own_stk H hm1 hx (H.stkR.mpr ?_)
    have := (inRange_iff hw8).mp hx'
    omega
  · have e : CopyMem n st.data = fun x ↦ scratchRet st.data n x ∨ InRange p c x := by
      funext x
      unfold CopyMem
      rw [hdi, hdx, or_comm]
    rw [e]
    exact p3
  have hQ' : reg { st'.data with dmem := d } .rax = reg st.data .rdi ∧ BytesAt d (reg st.data .rdi) (bytesOf st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat) ∧
      SameOutside st.data.dmem d (InRange (reg st.data .rdi) (reg st.data .rdx).toNat) ∧ Saved st.data { st'.data with dmem := d } := hQ
  rw [hdi, hsi, hdx] at hQ'
  obtain ⟨-, hb, hso, hsv⟩ := hQ'
  have hsame : SameOutside st.data.dmem st'.data.dmem fun x ↦ InRange p c x ∨ scratch st.data n x := fun x hx ↦
    (hs x fun h ↦ hx (.inr h)).trans (hso x fun h ↦ hx (.inl h))
  obtain ⟨k1, k2, k3, k4⟩ := plain_back H hk hA hS hn (own' := own) (L := []) hsp hdf hsame ⟨hsv.1, hkp⟩ hW (fun i hi hw ↦ by
      have hst := (slot_cases H hA (F := F) (by omega) hi).1
      exact ((hk.own_src hm1 hw).elim hst.1 fun ⟨b, hb, h⟩ ↦ hst.2.2 ⟨b, List.mem_cons_of_mem _ hb, h⟩).elim) (fun x hx hw ↦ hk.own_ps H hm1 hw hx) fun b hb' ↦ ⟨List.mem_cons_of_mem _ hb', hoff b hb'⟩
  refine cont st' hpc' k1 (fun i hi ↦ ?_) k2 k3 k4 hr'
  have hi' : i < c := by simpa [NativeRustcX64.bytesOf] using hi
  rw [hs _ fun hx ↦ hk.own_stk H hm1 (inRange_lt' hi') (stk_ret H (hk.callee_ret H (by omega) hn (show scratchRet st.data n (p + BitVec.ofNat 64 i) from Nat.lt_of_lt_of_le hx (Nat.le_add_right n 8))))]
  exact hb i hi

end

#guard_axioms memcpy_step

end ProverAsm.Whir.Rec.Kit
