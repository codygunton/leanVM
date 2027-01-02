module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Runtime.ClaimAlloc

/-!
# A walk of a claim that allocates, for a weaker cause

`AllocGo.because`: a walk that is safe at the host, for which a null answer gives `Host.refuses`, is one at the host whose cause `short` implies `Host.refuses`.
-/

namespace ProverAsm.Runtime

public section

variable [H : Host]

/-- What a returned call knows at the host with another cause is the same at the host. -/
theorem CallBack.of_because {short : Prop} {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {X : BitVec 64 → Prop} {st st' : MachineState}
    (h : @CallBack (Host.because short) S S' R W m bs X st st') : CallBack S S' R W m bs X st st' :=
  by obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b, c, d, e, f⟩

/-- A block that the claim was handed, at the host with another cause, is one at the host. -/
theorem NewBlock.of_because {short : Prop} {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {n : Nat}
    (h : @NewBlock (Host.because short) S R W m bs d p n) : NewBlock S R W m bs d p n :=
  by obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h; exact ⟨a, b, c, d, e, f, g, i, j⟩

/-- What `calloc` gives, at the host whose cause implies the host's. -/
theorem CallocBack.of_because {short : Prop} (hs : short → Host.refuses) {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs bs' : List (BitVec 64 × Nat)} {st st' : MachineState}
    (h : @CallocBack (Host.because short) S S' R W m bs bs' st st') : CallocBack S S' R W m bs bs' st st' :=
  ⟨h.1.of_because, h.2.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, hs c⟩) fun ⟨a, b, c, d⟩ ↦ ⟨a.of_because, b, c, d⟩⟩

/-- **A call of the allocator, at the host whose cause implies the host's.** -/
theorem AllocCall.because {short : Prop} (hs : short → Host.refuses) {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)}
    {st : MachineState} {G G' : List (BitVec 64 × Nat) → MachineState → Prop} (hG : ∀ bs st, G bs st → G' bs st) (h : AllocCall rt S tb R W m bs st G) :
    @AllocCall (Host.because short) rt S tb R W m bs st G' := by
  cases h with
  | pause h => exact @AllocCall.pause (Host.because short) _ _ _ _ _ _ _ _ _ fun d' hd ↦ hG _ _ (h d' hd)
  | tls h pc idx nw back => exact @AllocCall.tls (Host.because short) _ _ _ _ _ _ _ _ _ _ h pc idx nw fun st' hb hr ↦ hG _ _ (back st' hb.of_because hr)
  | malloc h pc pos back =>
    exact @AllocCall.malloc (Host.because short) _ _ _ _ _ _ _ _ _ _ h pc pos fun st' bs' hb hr ↦ hG _ _ (back st' bs' hb.of_because (hr.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, hs c⟩) fun ⟨a, b, c⟩ ↦ ⟨a.of_because, b, c⟩))
  | calloc h pc pos back => exact @AllocCall.calloc (Host.because short) _ _ _ _ _ _ _ _ _ _ h pc pos fun st' bs' hb ↦ hG _ _ (back st' bs' (hb.of_because hs))
  | memalign h pc al pos nw out back =>
    exact @AllocCall.memalign (Host.because short) _ _ _ _ _ _ _ _ _ _ h pc al pos nw out fun st' bs' hb hr ↦ hG _ _ (back st' bs' hb.of_because
      (hr.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, hs c⟩) fun ⟨a, p, b, c, d, e⟩ ↦ ⟨a, p, b, c.of_because, d, e⟩))
  | free h pc mem arg back => exact @AllocCall.free (Host.because short) _ _ _ _ _ _ _ _ _ _ h pc _ mem arg fun st' hb ↦ hG _ _ (back st' hb.of_because)
  | realloc h pc mem arg pos back =>
    exact @AllocCall.realloc (Host.because short) _ _ _ _ _ _ _ _ _ _ h pc _ mem arg pos fun st' bs' hr ↦ hG _ _ (back st' bs'
      (hr.imp (fun ⟨a, b, c, d⟩ ↦ ⟨a, b.of_because, c, hs d⟩) fun ⟨a, b, c, d, e⟩ ↦ ⟨a.of_because, b.of_because, c, d, e⟩))

/-- **The walk of a claim at the host whose cause implies the host's.** -/
theorem AllocGo.because {short : Prop} (hs : short → Host.refuses) {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
    {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} :
    ∀ {k : Nat} {bs : List (BitVec 64 × Nat)} {st : MachineState}, AllocGo rt S tb R W m Mid stop End k bs st → @AllocGo (Host.because short) rt S tb R W m Mid stop End k bs st
  | 0, _, _, h => h
  | _ + 1, _, _, h => by
    unfold AllocGo at h ⊢
    exact Eventually.monoR h fun _ h ↦ h.imp_right fun ⟨a, c⟩ ↦ ⟨a, AllocCall.because hs (fun _ _ ⟨x, y⟩ ↦ ⟨x, AllocGo.because hs y⟩) c⟩

end

end ProverAsm.Runtime
