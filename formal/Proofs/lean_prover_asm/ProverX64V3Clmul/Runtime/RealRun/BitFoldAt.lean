module

public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.BitFold.Contract

/-!
# `NewPre` at the entry of `BitFold::new`

`bitFoldParts`: **`NewPre rt S σ ws m`** by its clauses (`bitFoldPre_of`), but the runtime's invariant: `σ` is `Stop.σP`, `ws` the RDX scalars in memory at RSI.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64 ProverX64V3Clmul.BitFold
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-- The weights at RSI. -/
def bitFoldWs (s : Stop) : List LeanVM.Parameters.E := esOf s (s.reg .rsi) (s.reg .rdx).toNat

/-- The bytes that the callees of `BitFold::new` have below its own stack. -/
def bitFoldS : Nat := 2048

/-- **`NewPre`** by its clauses, `S` the callees' stack. -/
def bitFoldParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) : Parts :=
  let n := newStack S; let out := s.reg .rdi; let w := s.reg .rsi; let len := (s.reg .rdx).toNat
  [("RtPre", fun _ ↦ rtPreB R s n), ("df", fun _ ↦ dfB s), ("eq_hMod", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)), ("BytesAt", fun _ ↦ esAtB s w (bitFoldWs s)),
    ("OffStack", fun _ ↦ decide (24 * len < 2 ^ 64) && offStackRangeB s n w (24 * len) && offOwnB R s (w, 24 * len)), ("Mapped", fun _ ↦ mappedAtB s out outBytes),
    ("OffStack#2", fun _ ↦ offStackRangeB s n out outBytes && offOwnB R s (out, outBytes)), ("GotApart", fun _ ↦ gotApartB out outBytes), ("Apart", fun _ ↦ apartB out outBytes w (24 * len))]

/-- **The clause `p` of `NewPre`** at the stop `id`. -/
def bitFoldPremise (key id p : String) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let t := s!"S = {bitFoldS}; ws: the {(s.reg .rdx).toNat} scalars at {(s.reg .rsi).toNat}"
      (verdictOf (((bitFoldParts c.rcd s bitFoldS).lookup p).any (· ())) s!"rsp {s.reg .rsp}, rdi {s.reg .rdi}, {t}", t) }

end

public section

/-- **The parts give `NewPre`**, for a runtime whose invariant holds. -/
theorem bitFoldPre_of [Kraken.Labels] {R : Rec} {s : Stop} {S : Nat} {rt : Runtime} (h : (bitFoldParts R s S).all (·.2 ()) = true) (hinv : rt.Inv (s.σP R) s.data.dmem) :
    NewPre rt S (s.σP R) (bitFoldWs s) s.data := by
  simp only [bitFoldParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, ⟨⟨a0, a5⟩, a6⟩, a7, ⟨a8, a9⟩, b1, b2⟩ := h
  have hl : (bitFoldWs s).length = (s.reg .rdx).toNat := by simp [bitFoldWs, esOf]
  have h5 := offStackRange_of a5
  have h8 := offStackRange_of a8
  unfold NewPre
  dsimp only
  simp only [Stop.reg_data, hl]
  exact ⟨rtPreP_of a1 hinv, df_of a2, by rw [Stop.rsp_data]; exact a3, trivial, esAt_of a4, ⟨h5.1, h5.2, fun i hi ↦ offOwn_of a6 (inRange_add a0 hi)⟩, mappedAt_of a7,
    ⟨h8.1, h8.2, fun i hi ↦ offOwn_of a9 (inRange_add (by decide : outBytes < 2 ^ 64) hi)⟩, gotApart_of b1, apart_of b2⟩

#guard_axioms bitFoldPre_of

end

end ProverX64V3Clmul.Runtime.RealRun
