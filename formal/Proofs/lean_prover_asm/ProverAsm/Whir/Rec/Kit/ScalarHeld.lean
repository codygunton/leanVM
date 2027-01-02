module

public import ProverAsm.Whir.Rec.Kit.Scalar
public import ProverX64V3Clmul.Runtime.AllocAbort
public import Bridge.ProverAsm.Statement.Bus.Layout
import ProverAsm.Transcript.X64Tier.Grind.Entry
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# A call of `add_scalar` on a scalar in a held block

`scalar_pre_held`: its precondition, for a scalar in a block of the cut that is none of the `ProverState`'s. `es_get`: one scalar of a buffer of scalars.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (PsBufs)
open ProverAsm.Statement.TranscriptTier (AddScalarPre addScalarStack rcSize)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

public section

/-- **One scalar of a buffer.** -/
theorem es_get {d : DataMem} {p : BitVec 64} {xs : List E} {j : Nat} {x : E} (h : ProverAsm.Statement.Bus.EsAt d p xs) (hx : xs[j]? = some x) :
    BytesAt d (off p (24 * j)) x.toBytes ∧ 24 * j + 24 ≤ 24 * xs.length := by
  have hl : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  obtain ⟨hj, hxe⟩ := List.getElem?_eq_some_iff.mp hx
  refine ⟨fun i hi ↦ ?_, by omega⟩
  have e : xs.flatMap E.toBytes = (xs.take j).flatMap E.toBytes ++ (x.toBytes ++ (xs.drop (j + 1)).flatMap E.toBytes) := by
    conv => lhs; rw [← List.take_append_drop j xs, List.flatMap_append, List.drop_eq_getElem_cons hj, hxe, List.flatMap_cons]
  have ht : ((xs.take j).flatMap E.toBytes).length = 24 * j := by
    rw [length_flatMap hl, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hb := h.2 (24 * j + i) (by rw [e, List.length_append, ht, List.length_append]; omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hb]
  congr 1
  simp only [e]
  rw [List.getElem_append_right (by omega)]
  simp only [ht, Nat.add_sub_cancel_left]
  exact List.getElem_append_left hi

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m : MachineData}
  {F o n : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs} {ptr : BitVec 64}

/-- **A call of `add_scalar` at a cut meets its precondition**, the scalar `o` bytes into the held block `(ptr, n)`. -/
theorem scalar_pre_held (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : addScalarStack Sr + (F + 8) ≤ S)
    (hb : (ptr, n) ∈ own) (ho : o + 24 ≤ n) (hp : ptr ∉ pb.blocks.map (·.1)) (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own)
    (hnd : (pb.blocks.map (·.1)).Nodup) (hg : sp.ground = none) (hrdi : reg m .rdi = a.ps) (hrsi : reg m .rsi = off ptr o) {x : E} (hx : BytesAt m.dmem (off ptr o) x.toBytes) :
    AddScalarPre rt Sr σ' sp proof openings (heapOf pb) x m := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  have hr := R.off _ rc_region
  obtain ⟨-, hw, -⟩ := hk.la.2.2 _ (hk.own.live _ hb)
  have hw : ptr.toNat + n ≤ 2 ^ 64 := hw
  have s1 : NoWrap (off ptr o) 24 := by
    unfold NoWrap
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  have hin : ∀ {q}, InRange (off ptr o) 24 q → InRange ptr n q := fun h ↦ inRange_off h ho
  have hH := heap_of H hk hps hbl hnd
  obtain ⟨c1, c2, c3⟩ := caps_lt hps
  have hB := blocks_heapOf c1 c2 c3
  unfold AddScalarPre
  dsimp only
  rw [hrdi, hrsi]
  refine ⟨psCallPre (extra := [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (off ptr o, 24)]) H hk (by omega) hn h16 hH (fun b hb ↦ hbl b (hB ▸ hb)) ?_ (fun r hr' ↦ ?_) fun r hr' q hq ↦ ?_, rcAt hE hI htb hk, hg, hx⟩
  · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr'
    exact Fragment.apart_of_disjoint (show 0 < rcSize by decide) (show 0 < 24 by decide) hr.1.1 s1 fun q h1 h2 ↦ (ro_region H R hk (by omega) hn ⟨_, rc_region, h1⟩).2.2.2 ⟨_, hb, hin h2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨show 0 < rcSize by decide, hr.1.1⟩
    · exact ⟨show 0 < 24 by decide, s1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := ro_region H R hk (by omega) hn ⟨_, rc_region, hq⟩
      exact ⟨h1, h2, h3, fun ⟨b, hb, h⟩ ↦ h4 ⟨b, hbl b (hB ▸ hb), h⟩⟩
    · have hq := hin hq
      refine ⟨fun hs ↦ hk.own_stk H hb hq (stk_ret H (hk.callee_ret H (by omega) hn hs)), hk.own_ps H hb hq, fun h ↦ hk.own_rt hb hq (.inl h), fun ⟨b, hb', h⟩ ↦ hp ?_⟩
      have hb' := hB ▸ hb'
      have := live_eq hk.la (hk.own.live _ hb) (hk.own.live b (hbl b hb')) hq h
      exact List.mem_map.mpr ⟨b, hb', this ▸ rfl⟩

end

end ProverAsm.Whir.Rec.Kit
