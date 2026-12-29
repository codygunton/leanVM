import ProverAsm.Wave0.Run
import ProverAsm.Wave0.Ext.LoadedRun

/-! `loadedCheck` for `wave0.elf` at the captured bias and bindings, with changed inputs that it refuses, and the loaded
address of some labels (executed, no kernel proof). -/

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement.X64 Wave0.Host Wave0.Instance Wave0.Run
open Wave0.External

#eval show IO Unit from do
  let bs ← IO.FS.readBinFile (dir / "wave0.elf")
  let .ok lay := checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) | throw (IO.userError "not accepted")
  let elf ← IO.ofExcept (NativeRustc.Binary.Elf64.parse bs)
  let hash := ((← IO.Process.run { cmd := "sha256sum", args := #[(dir / "loaded-start.json").toString] }).takeWhile (· != ' ')).toString
  expect "the captured artifact" true (hash == captureHash)
  let cap ← IO.ofExcept (readCapture (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "loaded-start.json"))))
    "f5710578a8cac068e1d632c11b236f84fdb28d48784f6c2b245cc6b283c4aa8e")
  let bias := cap.bias
  let loaded (l : Kraken.Label) : Option Nat := (cap.slots.find? (·.1 == l)).map (·.2)
  let X := extSecs elf lay bias loaded windows
  IO.println s!"bias {bias}"
  expect "instanceCheck [], link-time" true (instanceCheck [] elf lay X bias loaded)
  expect "loadOk" true (loadOk lay bias)
  expect "structuralOkExt, moved" true ((loadLay lay bias).structuralOkExt proverX64ElfSpec (X.map (loadSec loaded bias)))
  expect "loadedCheck" true (loadedCheck elf lay X bias loaded)
  expect "bias one byte on" false (loadedCheck elf lay X (bias + 1) loaded)
  expect "bias one page on, the bindings kept" false (loadedCheck elf lay X (bias + 4096) loaded)
  expect "bias near the top" false (loadOk lay (2 ^ 64 - 4096))
  let other (l : Kraken.Label) := if l == "free" then (loaded l).map (· + 1) else loaded l
  expect "free bound one byte on" false (loadedCheck elf lay X bias other)
  let secs := loadedSecs lay X bias loaded
  for l in ["memcpy", "memmove", "free", gotLabel "free", ProverX64V3Clmul.Field.BitFoldBitFoldBitFold.entryLabel,
      ExecuteTableLabel, "__pthread_get_minstack"] do
    IO.println s!"{l}: link {(headAddr (lay.rawSectionsExt pinnedSpec X) l)}, loaded {headAddr secs l}, captured {loaded l}"
