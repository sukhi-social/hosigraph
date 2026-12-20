-- SPDX-License-Identifier: BlueOak-1.0.0
-- A first program: write, read "now", read the past.  How to run it: docs/guide/getting-started.md
{-# LANGUAGE OverloadedStrings #-}
import           Control.Exception (bracket)
import qualified Data.Map as M
import           Hosigraph

-- The Rust khana: nothing else to install or start.
cfg :: HosiConfig
cfg = defaultConfig
  { hcKhanaBackend = khanaRust
  , hcPrimaryKey   = Just (PrimaryKey "person/public-id" TString) }   -- the ids your program chooses

schema :: Schema
schema = M.fromList [("person/name", attr TString), ("person/age", attr TLong)]

main :: IO ()
main = bracket (openHosiWith cfg "/tmp/hosi-first" schema) closeHosi $ \h -> do
  -- write three facts about one new entity; all of them go in, or none
  r <- write h [ Create (NewEntity 1) "person/public-id" (Lit (VStr "u_frege"))
               , Create (NewEntity 1) "person/name"      (Lit (VStr "Frege"))
               , Create (NewEntity 1) "person/age"       (Lit (VInt 70)) ]
  let frege = wrTemps r M.! 1                       -- "u_frege"

  getEntity h frege >>= print                                                             -- now, by id
  query h "[:find ?n :where [?e :person/name ?n]]" [] [RAttr "person/name"] >>= print     -- now, by Datalog
  _ <- seal h                                       -- freeze the log into chunks
  history h frege >>= mapM_ print                   -- the past
