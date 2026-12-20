libraryDependencies += "org.scalameta" %% "munit" % "1.3.6" % Test
libraryDependencies ++= Seq(
  "qa.hedgehog" %% "hedgehog-core" % "0.16.0" % Test,
  "qa.hedgehog" %% "hedgehog-runner" % "0.16.0" % Test
)

Test / fork := true
