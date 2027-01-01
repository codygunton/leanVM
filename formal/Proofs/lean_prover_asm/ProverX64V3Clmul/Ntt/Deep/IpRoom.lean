module

import ProverAsm.Runtime.RunData
public import ProverX64V3Clmul.Ntt.Deep.IpAlone
public import ProverAsm.Runtime.X64.LoneRoom
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on one thread, with room in the heap

`ip_alone` runs the closure to its return or to a stop, as an allocation may fail. Here the heap has room, so none
fails, and the closure returns.

- `SinkRoom`: the sink's contract with room for `A` bytes: it returns.
- `Left`: the room left at each position of the run.
- `ip_room`: the run. Its premise on the lines, `x.need < 2 ^ 55`, excludes the only other stop, their overflow.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Runtime

set_option Elab.async false

@[expose] public section

/-- **The sink's contract with room in the heap**: from room for `A + a` bytes it returns, as `SinkSpec` has it, and
leaves room for `a`. -/
def SinkRoom [Host] (rt : Runtime) (Rm : Nat → Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (A : Nat) : Prop :=
  ∀ a σ k first xs m, SinkCalled rt S sink j J H σ k first xs m → (Rm (A + a)).Inv σ m.dmem →
    Eventually (step1 Host.exe) (RetOf (fun m m' => ∃ σ', SinkBack rt S j J H σ σ' first xs m m' ∧
      (Rm a).Inv σ' m'.dmem) m) ⟨m, sink.entry⟩

/-- **The room at position `e` of block `i`**: for five own segments of at most `Ao` bytes and one call of the sink of
`As` for each block from `i` on, for the last own segment, and for `a` bytes. No allocation failed before. -/
def Left (Rm : Nat → Runtime) (m0 : MachineData) (stop Ao As a i e : Nat) (γ : Ghost) (st : MachineState) : Prop :=
  (∃ r, (Rm r).Inv γ.rt st.data.dmem ∧ (stop - i) * (5 * Ao + As) + Ao + a ≤ r + e * Ao) ∧
    (e = 3 → ¬ Refused m0 st)

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 As a : Nat} {P : SinkParts Loc}
  {Bad : BitVec 64 → Prop} {c : Claim} {m0 : MachineData} {B : DataMem} {Rm : Nat → Runtime}

/-- **The turns with room in the heap**: no stop. -/
theorem turns_room (h : IpRun D x k ka kf kr N0 P Bad c m0) (L : RoomLib D.rt Rm (D.tbs c.worker))
    (hneed : x.need < 2 ^ 55) (hsink : SinkRoom D.rt Rm P.S P.sink P.j P.J P.H As) :
    Turns D x k ka kf P Bad B c m0 (fun _ => False) (Left Rm m0 c.stop (alignedRoom (askMost x)) As a) := by
  refine ⟨fun i e γ st hi hO A ⟨⟨r, hI, hr⟩, hx⟩ => ?_, fun i γ m1 A hE hF hC ⟨⟨r, hI, hr⟩, _⟩ => ?_⟩
  · generalize hAo : alignedRoom (askMost x) = Ao at hr ⊢
    have hle : Ao ≤ r := by
      rcases hi with ⟨hi, he⟩ | ⟨rfl, he⟩
      · obtain ⟨j, hj⟩ : ∃ j, c.stop - i = j + 1 := ⟨c.stop - i - 1, by omega⟩
        have h4 : e * Ao ≤ 4 * Ao := Nat.mul_le_mul_right _ (by omega)
        rw [hj, Nat.add_mul j 1, Nat.one_mul] at hr
        omega
      · obtain rfl : e = 0 := by omega
        omega
    have t := h.ok
    refine (h.lib.quiet (run_kept (run_data (ip_own_ends (JobPlace.alone h.place) (alone_rep h.reads) h.site.alone h.co hi A.rep hO)
      (.of_inv A.rep.1.1.1.1 fun q hq =>
      (h.ok.ownFoot c m0 i e γ st (aloneS D) q h.co h.rsp A.rep hO hq).2.1)))).bindR fun s ⟨hs, hso, _⟩ => ?_
    have hI' : (Rm r).Inv γ.rt s.data.dmem := (Rm r).inv_frame _ _ _ hI fun q ho => hso q fun hq =>
      (t.ownFoot c m0 i e γ st (aloneS D) q h.co h.rsp A.rep hO (.inr hq)).2.1 ho
    rcases hs with ⟨-, ⟨-, hs⟩ | ⟨he, hs⟩⟩ | hs
    · exact absurd hs (Nat.not_le_of_lt hneed)
    · exact absurd hs (hx he)
    have hR : RoomEnd (D.rt.at γ.rt) (D.tbs c.worker) (askMost x) (Rd0 D x c m0 γ) (Wr0 D c m0 γ)
        (fun fr s' => OwnNext D (aloneParts D P) (ipTramp D x k ka kf (aloneParts D P)) Bad c m0 i e γ st (aloneS D) fr
          none s' ∧ (e = 2 → ¬ Refused m0 s')) s := by
      rcases hs with hs | ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨n, hn, hs⟩
      · exact .inl hs
      · exact RoomEnd.mono (fun _ _ h => ⟨h, fun e => absurd e he⟩) (.inr (.inl hs))
      · exact .inr (.inr (.inl (hs.mono fun _ h => ⟨h, fun e => absurd e he⟩)))
      · exact .inr (.inr (.inr ⟨6, n, by decide, hn, hs.mono fun _ h e0 => ⟨h, fun _ hx => hx.2 e0⟩⟩))
    refine (L.segEnd hI' (a := r - Ao) (by omega) hR).monoR fun s' ⟨fr, σ', ⟨hn, hx'⟩, hr'⟩ =>
      .inr ⟨fr, hn, fun γ' hg => ⟨⟨r - Ao, L.room _ _ _ _ hr' hg.1.1, ?_⟩, fun e => hx' (by omega)⟩⟩
    rw [Nat.add_mul e 1, Nat.one_mul]
    omega
  · obtain ⟨j, hj⟩ : ∃ j, c.stop - i = j + 1 := ⟨c.stop - i - 1, by have := hF.hi; omega⟩
    rw [hj, Nat.add_mul j 1, Nat.one_mul] at hr
    refine (hsink (r - As) γ.rt P.k _ _ m1 (A.called h hF.hi hC) (L.mono (by omega) _ _ hI)).monoR
      fun st' ⟨hpc, hrsp, σ, hb, hr'⟩ => ?_
    obtain ⟨b1, b2⟩ := A.back h hE hF hpc hrsp hb
    refine .inr ⟨_, b1, b2, ⟨r - As, hr', ?_⟩, fun e => absurd e (by decide)⟩
    rw [show c.stop - (i + 1) = j by omega]
    omega

/-- **`DeepPass::in_place`'s closure on one thread, with room in the heap**: from its entry on all tasks to its return,
where memory is the sink's effect on all blocks, from `B`, and room for `a` bytes is left. -/
theorem ip_room (h : IpRun D x k ka kf kr N0 P Bad c m0) (L : RoomLib D.rt Rm (D.tbs c.worker))
    (hneed : x.need < 2 ^ 55) (hsink : SinkRoom D.rt Rm P.S P.sink P.j P.J P.H As)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) (hm : m0.dmem = D.mem) (hinv : P.j.Inv D.mem)
    (hready : ∀ t < c.stop, BlockReady P.j P.first P.k P.blk t D.mem)
    (hB : ∀ q, JobByte P.J P.H D.mem q → D.mem.get? q = B.get? q)
    (hroom : (Rm (c.stop * (5 * alignedRoom (askMost x) + As) + alignedRoom (askMost x) + a)).Inv D.σ D.mem) :
    Eventually (step1 Host.exe) (fun st => ∃ γ, IpFin D c m0 (γ.tok c.worker) st ∧
      Alone D x k ka kf P B c m0 c.stop γ st.data.dmem ∧ (Rm a).Inv γ.rt st.data.dmem) ⟨m0, D.job.entry⟩ := by
  have h0 : Left Rm m0 c.stop (alignedRoom (askMost x)) As a 0 0 (entGhost D) ⟨m0, D.job.entry⟩ := by
    refine ⟨⟨c.stop * (5 * alignedRoom (askMost x) + As) + alignedRoom (askMost x) + a, ?_, ?_⟩,
      fun e => absurd e (by decide)⟩
    · show (Rm _).Inv D.σ m0.dmem
      rw [hm]
      exact hroom
    · rw [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
  refine ((turns_room h L hneed hsink).run h hpre hid hm hinv hready hB h0).monoR fun st hs => ?_
  obtain ⟨γ, h1, h2, ⟨r, hI, hr⟩, -⟩ := hs.resolve_left id
  exact ⟨γ, h1, h2, L.mono (by omega) _ _ hI⟩

end

end

#guard_axioms ip_room

end ProverX64V3Clmul.Ntt.Deep
