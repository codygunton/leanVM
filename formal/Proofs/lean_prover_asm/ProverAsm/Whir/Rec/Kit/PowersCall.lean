module

public import ProverAsm.Whir.Rec.Kit.Sampler
public import ProverAsm.Contract.Bus.TableInputs
import ProverAsm.Heavy

/-!
# A call of `powers` inside the recursive prover

`powers_pre`: its precondition, for a result and a base in the frame. `powers_back`: the cut after it: the powers' buffer is a new held block.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Contract.Bus.TableInputs (PowersPre PowersPost powersTables bufBlock)
open LeanVM.Parameters

public section

theorem powersTables_sub : ∀ t ∈ powersTables, t ∈ recTables ++ calleeTables := by decide +kernel

variable [Kraken.Labels] {rt : Runtime} {S N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {F f' o o' n : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {x : E}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc

/-- **A call of `powers` at a cut meets its precondition**: its result at the code offset `o`, its base at `o'`. -/
theorem powers_pre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : Kept' (F + 8) taken a.ps m0 σ' lines own m)
    (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : N + (F + 8) ≤ S) (ho : o + 24 + 48 ≤ F) (ho' : o' + 24 + 48 ≤ F) (hoo : o + 24 ≤ o' ∨ o' + 24 ≤ o) (hrdi : reg m .rdi = slot m0 F o)
    (hrsi : reg m .rsi = slot m0 F o') (hrdx : (reg m .rdx).toNat = n) (h1 : n < 2 ^ 58) (hx : EAt m.dmem (slot m0 F o') x) : PowersPre rt N σ' x n m := by
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have R := ro_of hE hI
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H hA hk hF hn ho
  obtain ⟨r1, r2, r3, r4⟩ := slot_region H hA hk hF hn ho'
  have hsub : ∀ r ∈ tableRegions powersTables, r ∈ readOnly := fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, powersTables_sub t ht, rfl⟩))
  have R' := R.sub hsub
  have htab : TablesAt m0 S powersTables := fun t ht ↦ hE.pre.2.2.2.2.1.2.2.1 t (powersTables_sub t ht)
  have hL : Lent S N a.ps own m0 m [(slot m0 F o, 24)] := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨s1, fun q hq ↦ ⟨(s4 q hq).2.2.2.2.1, (s4 q hq).1⟩⟩
  have hreg := hL.regionsRo H hk (by omega) (by omega) hn (fun r hr h0 ↦ by obtain rfl := List.mem_singleton.mp hr; exact absurd h0 (by show ¬ (24 : Nat) = 0; decide)) (List.pairwise_singleton _ _) R'
    (by intro r hr; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact (show ∀ t ∈ powersTables, 0 < t.2.length by decide) t ht)
    (fun r hr h0 ↦ by obtain rfl := List.mem_singleton.mp hr; exact absurd h0 (by show ¬ (24 : Nat) = 0; decide))
  have h8 : (rspOf m).toNat % 16 = 8 := (hk.rule H h16 (by omega)).1
  unfold PowersPre
  rw [hrdi, hrsi]
  refine ⟨hk.rtPre H (by omega) hn, hk.df, h8, s2, hrdx, h1, ⟨r1, hx⟩, R'.tablesAt H hk (by omega) hn htab, hreg.1, fun t ht ↦ ?_, fun t ht r hr ↦ ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨offStack_of H hk (by omega) hn r1 (fun q hq ↦ (r4 q hq).1) (fun h ↦ absurd h (by show ¬ (24 : Nat) = 0; decide)), fun i hi ↦ (r4 _ (inRange_lt' hi)).2.2.1, r3⟩
    · exact hreg.2.1 t ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · obtain rfl := List.mem_singleton.mp hr
      refine Fragment.apart_of_disjoint (by show 0 < 24; decide) (by show 0 < 24; decide) r1 s1 fun q hq hq' ↦ ?_
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      rw [slot_add] at hq'
      have := slot_in H hA (by omega) (by omega) (by omega) hq'
      omega
    · exact hreg.2.2 t ht r hr

variable {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}

/-- **The `ProverState`'s bytes across a call into the runtime** that gives it none of them. -/
theorem ps_keep_rt {G : BitVec 64 → Prop} {σ'' : RtState} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : Kept' (F + 8) blocks ps m0 σ' lines own m) (hF : 48 ≤ F) (hn : N + (F + 8) ≤ S)
    (hp : RtPost rt N σ' σ'' G m m') (hG : ∀ q, InRange ps 288 q → ¬ G q) : Eqs m.dmem m'.dmem ps 288 := fun i hi ↦ by
  have hq := inRange_lt' (a := ps) hi
  obtain ⟨-, h2, -⟩ := hk.mine H (by omega) (.inr (.inl hq))
  refine hp.2.2.2.1 _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact h2 (.inl hx)
  · exact H.stk_blocks (stk_ret H (hk.callee_ret H (by omega) hn (by unfold scratch scratchRet InRange at *; omega))) ⟨_, List.mem_cons_self, hq⟩
  · exact hG _ hq hx
  · exact h2 (.inr (.inl hx))

/-- **The cut after a call of `powers`.** -/
theorem powers_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : Kept' (F + 8) blocks ps m0 σ' lines own m) (hF : 48 ≤ F)
    (hn : N + (F + 8) ≤ S) (ho : o + 24 + 48 ≤ F) (hrdi : reg m .rdi = slot m0 F o) (h3 : 0 < n) (hpost : PowersPost rt N σ' x n m m') (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    ∃ σ'' ptr, Kept' f' blocks ps m0 σ'' lines ((ptr, 24 * n) :: own) m' ∧ FrSame m0 F (F + 8 + 8) [(o, o + 24)] m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem ∧
      (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ Eqs m.dmem m'.dmem ps 288 ∧ ProverAsm.Statement.Bus.VecEAt m'.dmem (slot m0 F o) ptr (LeanVM.Protocol.Verifier.powers x n) := by
  obtain ⟨σ'', ptr, hp, hng, -, hdf, hv, -, hl, hnew⟩ := hpost
  simp only [hrdi] at hp hv
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H hA hk hF hn ho
  have hl : σ''.live = (ptr, 24 * n) :: σ'.live := by
    rw [hl, bufBlock, ite_eq_right (by omega)]
    rfl
  have hnew := hnew.resolve_left (by omega)
  obtain ⟨k1, k2, k3, k4⟩ := new_back (L := [(o, o + 24)]) H hA hk hF hn hp hng hdf hl (by show 0 < 24 * n; omega) (fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact (hnew.1.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id)
    (fun q hq ↦ (s4 q hq).2.2.2.2.1) (fun b hb q hq hg ↦ (s4 q hg).2.2.2.1 ⟨b, hb, hq⟩)
    (fun i hi hg ↦ ⟨_, List.mem_cons_self, slot_in H hA (by omega) (by omega) hi hg⟩) hrsp
  exact ⟨σ'', ptr, k1, k2, k3, k4, ps_keep_rt H hk hF hn hp fun q hq hg ↦ (s4 q hg).2.1 hq, hv⟩

end

end ProverAsm.Whir.Rec.Kit
